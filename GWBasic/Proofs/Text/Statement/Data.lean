import GWBasic.Proofs.Text.Statement.Fields
import GWBasic.Proofs.Text.Statement.DataBoundary
import GWBasic.Proofs.Text.Statement.Command
import GWBasic.Proofs.Text.Control.Keyword

/-! DATA consumes the literal part of its line. It may terminate at
a colon, in which case both interpreters continue on the same suffix. -/

namespace GWBasic.Proofs.Text.Statement.Data

open Core AArch64 Interactive
open Interactive.Entry (Frame located splitGas)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (Shape)
open Interactive.Entry.Flow.Lexical (field)
open Spec (Code Token)
open Spec.Parser (splitStatement skipSeparators)
open Record (unpack)

variable {w packed : Spec.Workspace} {env : Runtime} {P : Invariant}
variable {s : CPU.State} {stop gas need : Nat} {xs : Code} {b : UInt8}

/-- A successful scan has reached exactly one of the two exits. -/
inductive Found (xs src : Code) (stop : Nat) (s : CPU.State) : Int64 → Prop where
  | endLine (empty : src = []) (cursor : Cursor stop [] s) : Found xs src stop s textpc%L.endLine
  | separator {ys : Code} (suffix : List.IsSuffix (.char ':' :: ys) xs) (aligned : Screen.Aligned (.char ':' :: ys))
      (shape : Shape .code src) (inverse : unpack (skipSeparators (.char ':' :: ys)) = src)
      (cursor : Cursor stop ((Token.char ':' :: ys).flatMap tokenBytes) s) :
      Found xs src stop s textpc%L.afterStatement

theorem Found.cons {src pc} (t : Token) (found : Found xs src stop s pc) :
    Found (t::xs) src stop s pc := by
  cases found with
  | endLine h cur => exact .endLine h cur
  | separator tail align shape inv cur =>
    exact .separator (tail.trans (List.suffix_cons _ _)) align shape inv cur

theorem scan (q : Bool) (aligned : Screen.Fields q xs) (ok : CodeOK xs) (shape : Shape (field q) (unpack xs))
    (cur : Cursor stop (b :: xs.flatMap tokenBytes) s)
    (enough : need + 9 * xs.length + 9 ≤ gas) :
    ∃ pc g t, need ≤ g ∧ Frame s t Changes ∧ Found xs (rest q xs) stop t pc ∧
      exec gas (loop q) s = Block.stop g (located pc t) := by
  induction xs generalizing s gas q b with
  | nil =>
    obtain ⟨k,rfl⟩ := splitGas gas 9
    obtain ⟨g,t,left,fr,tail,path⟩ := step q cur k
    exact ⟨_,g,t,by omega,fr,.endLine rfl tail,
      path.trans (Block.exit (region := region) (pc := textpc%L.endLine) (by decide +kernel) g t)⟩
  | cons y ys ih =>
    obtain ⟨c,rfl⟩ := literal q shape
    rw [List.length_cons] at enough
    obtain ⟨k,rfl⟩ := splitGas gas 9
    obtain ⟨g,t,left,fr,tail,path⟩ := step q cur k
    change exec _ _ _ = exec g (next q c.toNat.toUInt8) t at path
    rw [test q ok] at path
    split at path
    · rename_i yes
      obtain ⟨rfl,rfl⟩ := yes
      obtain ⟨after,inv⟩ := colon shape ok.tail
      exact ⟨_,g,t,by omega,fr,.separator ⟨[],rfl⟩ aligned after inv tail,
        path.trans (Block.exit (region := region) (pc := textpc%L.afterStatement) (by decide +kernel) g t)⟩
    · rename_i more
      rw [Screen.Fields,ite_eq_right more] at aligned
      obtain ⟨nextShape,eq⟩ := decode q ok shape more
      obtain ⟨pc,j,u,lo,last,found,run⟩ := ih _ aligned ok.tail nextShape (b := c.toNat.toUInt8)
        tail (gas := g) (by omega)
      rw [eq]
      exact ⟨pc,j,u,lo,fr.trans last,found.cons _,path.trans run⟩

theorem specification (cmd : Command w env) (start : normalized cmd.row = .keyword .data :: xs) :
    cmd.spec = Spec.Session.lift env (Spec.advance .terminal (env.state w cmd.pending)
      ⟨cmd.loc,rest false xs,cmd.following⟩) := by
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change skipSeparators cmd.row.source.body = .keyword .data :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  change Spec.Session.lift env (Spec.execute .terminal (env.state w cmd.pending)
    ⟨cmd.loc,cmd.row.source.body,cmd.following⟩) = _
  rw [Spec.execute,Spec.parseStatement]
  dsimp only
  rw [parsed]
  rfl

theorem tokens_le (ts : Code) : ts.length ≤ (ts.flatMap tokenBytes).length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    have positive : 0 < (tokenBytes t).length := by
      rw [token_size]
      cases t with
      | numeric v => cases v <;> simp [Token.size]
      | _ => simp [Token.size]
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    omega

theorem correct (cmd : Direct w env packed) (h : handler (body cmd.row) = .data) :
    Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,_⟩ := Control.starts (k := .data) cmd.ok h
  have ok := cmd.normal
  have cur := cmd.cursor
  have parsed := semantic cmd.ok
  have atData := cmd.here
  rw [h] at atData
  rw [physical cmd.ok,start] at cur
  rw [start] at ok parsed
  have shape := cmd.row.shape.separators
  rw [parsed] at shape
  have fields : Shape (field false) (unpack xs) := Shape.step shape
  change Cursor cmd.row.stop (keywordByte .data :: xs.flatMap tokenBytes) cmd.cpu at cur
  have bound := tokens_le xs
  have gas : 660000 + 9 * xs.length + 9 ≤ cmd.gas := by
    have := cur.fits
    have len := cur.size
    rw [List.length_cons] at len
    have ge := cmd.enough
    unfold reserve at ge
    omega
  obtain ⟨pc,g,t,lo,fr,found,path⟩ := scan false (Screen.dataStart (start ▸ cmd.row.begins.skip : Screen.Begins (.keyword .data :: xs))) ok.tail fields cur gas
  obtain ⟨u,rep,upper,_,run⟩ := Block.reaches atData.rep path
  have reached := atData.advance rep upper (fun _ _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
  have here : Reader.Result t u pc t u :=
    ⟨rep,reached.base,reached.stack,reached.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  have saved := cmd.saved.unchanged reached.memory
  have ctx := cmd.work.move fr
  change Matches _ cmd.command.spec _
  rw [specification cmd.command start,Direct.run,run]
  cases found with
  | endLine empty _ =>
    rw [empty]
    exact (end_line saved ctx here (gas := g) (by omega)).matches
  | @separator ys suffix align valid inv cursor =>
    have tail : List.IsSuffix xs cmd.row.encoded.body := by
      have sub : List.IsSuffix (normalized cmd.row) cmd.row.encoded.body := List.dropWhile_suffix _
      rw [start] at sub
      exact (List.suffix_cons _ _).trans sub
    have edge : Rest cmd.row (.char ':' :: ys) (rest false xs) :=
      ⟨suffix.trans tail,valid,inv,.inl align,.inr (.inr ⟨_,rfl⟩)⟩
    exact edge.run cmd.ok cmd.pending saved ctx (cmd.buffer.same fr.mem) here cursor
      (by have := cursor.size; have := cursor.fits; omega)

end GWBasic.Proofs.Text.Statement.Data
