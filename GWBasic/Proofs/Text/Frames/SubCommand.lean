import GWBasic.Proofs.Text.Frames.ScanModes
import GWBasic.Proofs.Text.Frames.Push
import GWBasic.Proofs.Text.Listing.Correction
import GWBasic.Proofs.Text.Control.Failure
import GWBasic.Proofs.Text.Control.NextChar
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas encoded)
open Interactive.Entry.Flow (packed head size splitArgs)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Fragment handler body)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow.Stack (base)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {xs ys : Code} {pc dst : Int64}
  {P : Invariant}

/-! Every GOSUB suffix reaches saveSub at precisely the return point chosen by the source parser. -/

section
open Statement (Rest)
open Spec (Token)
open Interactive.Entry.Flow (ContextMode)
open Expression renaming Path → Steps
open Spec.Parser (returnPoint)

variable {a : Nat} {r : Fragment} {v : CPU.State} {x : Token} {q : ContextMode} {c : Char}

theorem scan (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (h : Track q xs) (cur : Cursor stop (packed xs) s) :
    ∃ t ys, Steps (13+26*xs.length) (scanPC q) s textpc%L.saveSub t ∧
      Frame s t scanRegs ∧ Cursor stop (packed ys) t ∧ Rest r ys (resumeAt q (unpack xs)) := by
  induction xs generalizing q s with
  | nil =>
    obtain ⟨t,path,fr,last⟩ := decode q cur
    rw [nextPC.eq_def,ite_eq_left (show head [] = 0 by rfl)] at path
    rw [show resumeAt q (unpack []) = [] by cases q <;> rfl]
    exact ⟨t,[],path,fr.weaken (by decide),last,suf,trivial,rfl,
      .inl ⟨0,false,[],by intro c m;contradiction,rfl⟩,.inl rfl⟩
  | cons x xs ih =>
    rw [List.length_cons]
    obtain ⟨u,first,fr,next⟩ := decode q cur
    rcases transition a suf h with ⟨exit,rest⟩ | ⟨k,go,mode',eq⟩
    · rw [exit] at first
      exact ⟨u,_,first.extend (by omega),fr.weaken (by decide),next,rest⟩
    rw [go] at first
    obtain ⟨v,second,keep,after⟩ := skip k a.ok next
    obtain ⟨t,ys,path,ft,last,rest⟩ := ih a.tail ((List.suffix_cons _ _).trans suf) mode' after
    rw [eq]
    exact ⟨t,ys,((first.add second).add path).extend (by omega),
      ((fr.weaken (by decide)).trans keep).trans ft,last,rest⟩

theorem suffix (h : Active w env shadow loc lines textpc%L.subSuffix s m)
    (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body) (ready : Loose xs)
    (cur : Cursor stop (packed xs) s) (enough : need+13+26*xs.length ≤ gas) :
    ∃ g t u ys, need ≤ g ∧ Active w env shadow loc lines textpc%L.saveSub t u ∧
      Frame s t scanRegs ∧ Cursor stop (packed ys) t ∧ Rest r ys (returnPoint false false (unpack xs)) ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨t,ys,⟨k,le,steps⟩,fr,last,rest⟩ := scan (q:=.code) a suf ready cur
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,atSave,run⟩ := Path.reach h fr (steps 0) g
  exact ⟨g,t,u,ys,by omega,atSave,fr,last,rest,run⟩

end

/-! GOSUB first locates the saved continuation, then checks frame capacity and takes the ordinary jump. -/

section
open Path
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Spec.Parser (returnPoint)

variable {i j n : Nat} {b : UInt8} {r : Fragment} {v : CPU.State} {pending : Spec.Pending}

theorem subCall (h : Active w env shadow loc lines textpc%L.subSuffix s m)
    (ok : CodeOK r.encoded.body) (src : SourceAt w shadow r s loc lines stop)
    (input : Expression.Input r xs) (cur : Cursor stop (packed ys) s)
    (cross : Reference.Skipped xs ys) (small : n ≤ 65529) (val : s.get .X17 = .ofNat 64 n)
    (pending : Spec.Pending) (lo : 4000000 ≤ gas) :
    let next : Spec.Cursor := ⟨loc,returnPoint false false (unpack xs),lines⟩
    Matches (Related P) (lift env (if env.stack.length ≥ Spec.frameLimit then
      Spec.report .terminal (env.state w pending) loc .memory else
      Spec.jump .terminal {(env.state w pending) with stack:=.sub next::env.stack} next n))
      (Console.cycle .terminal gas (.running none m)) := by
  dsimp only
  obtain ⟨ready,eq⟩ := crossed cross (.start input.aligned)
  have length : ys.length ≤ stop := Nat.le_trans (Statement.Data.tokens_le ys) cur.size
  have := cur.fits
  obtain ⟨j,t,u,zs,left,last,ft,next,rest,path⟩ := suffix h
    (input.toTail.toTokens.sub cross.suffix.subset) (cross.suffix.trans input.suffix) ready cur
    (gas:=gas) (need:=2000050) (by omega)
  obtain ⟨k,rfl⟩ := splitGas j 8
  obtain ⟨g,b,z,le,fb,check,ptr,_,run⟩ := available last (dst:=textpc%L.saveSub_4) (textstep%L.saveSub _) k
  rw [path,run,eq]
  by_cases full : env.stack.length ≥ Spec.frameLimit
  · rw [ite_eq_left full] at check ⊢
    exact check.fail Repair.correction .memory pending (by omega)
  rw [ite_eq_right full] at check ⊢
  obtain ⟨l,rfl⟩ := splitGas g 36
  have room := Nat.lt_of_not_ge full
  obtain ⟨i,c,v,enough,jump,keep,save⟩ := pushSub check ok ((src.keep ft).keep fb)
    (Reference.keep next fb) rest (ptr room) room l
  rw [save]
  exact jump.jump (keep.trans ((fb.reg _ (by decide)).trans ((ft.reg _ (by decide)).trans val)))
    small pending _ (by omega)

end

/-! Calls from a direct command or from a running program use the same return scanner. -/

open Path
open Interactive.Entry.Flow (mode split_spaces reference_none)
open Statement (Command physical semantic)
open Spec.Session (lift)
open Interactive.Entry (leading_le)
open Spec.Parser (returnPoint)

variable {j n a : Nat} {b : UInt8} {v : CPU.State} {pending : Spec.Pending} {row : Nat}

verify_text L.goSub .. L.goSub_20

theorem subArgument : Interactive.Entry.Test.Checks exec .X1 textpc%L.goSub_20 textpc%L.goSub_4 GoTo.tests := by
  text_chain L.goSub_4 to L.goSub_20

theorem subTarget : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.goSub_20 (CPU.widen b) GoTo.tests =
    if digit b then textpc%L.goSub_20 else textpc%L.syntax := by decide +kernel

theorem subCommand (cmd : Command w env) (eq : handler (body cmd.row) = .goSub)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.goSub s m)
    (cur : Cursor stop (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k:=.goSub) cmd.ok eq
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .goSub :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  let st := env.state w cmd.pending
  let pos : Spec.Cursor := ⟨cmd.loc,cmd.row.source.body,cmd.following⟩
  change Matches _ (lift env (Spec.execute .terminal st pos)) _
  have input := Expression.keyword cmd.ok start
  have parse : Spec.parseStatement pos.body = .ok (.goSub (splitArgs (unpack (spaces xs))).1,
      returnPoint false false (unpack (spaces xs))) := by
    have skip := (crossed (.blanks xs) (.start (Expression.afterKeyword start))).2
    change Spec.parseStatement cmd.row.source.body = _
    rw [Spec.parseStatement,parsed,←skip,←a.source,split_spaces]
    rfl
  rw [Spec.execute,parse]
  change Matches _ (lift env (Spec.goSub .terminal st ⟨cmd.loc,returnPoint false false (unpack (spaces xs)),
    cmd.following⟩ (splitArgs (unpack (spaces xs))).1)) _
  rw [physical cmd.ok,start] at cur
  change Cursor stop (keywordByte .goSub :: packed xs) s at cur
  have len := cur.size
  rw [List.length_cons] at len
  have := cur.fits
  have lead := leading_le (packed xs)
  unfold Statement.reserve at enough
  obtain ⟨g,t,u,le,atArg,fr,next,path⟩ := callNext h cur (dst:=textpc%L.goSub_4)
    (textstep%L.goSub _) (gas:=gas) (need:=5000004) (by omega)
  rw [a.bytes] at next
  obtain ⟨j,b,v,lo,ft,atNum,here,step⟩ := test subArgument atArg next (need:=5000000) (gas:=g)
    (by change 5000000+4 ≤ g;omega)
  rw [subTarget] at here
  rw [path,step,Spec.goSub]
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d] at here
    have sz : size (spaces xs) ≤ stop := atNum.size
    obtain ⟨k,c,z,ys,n,left,fc,cur',small,val,⟨tail,num,_⟩,cross,live,run⟩ :=
      Reference.call here.toLive a.rest atNum d (pc:=textpc%L.subSuffix)
        (textstep%L.goSub_20 _) (gas:=j) (need:=4000000) (by omega)
    rw [num,run]
    exact subCall (here.keep fc live) cmd.ok (((src.keep fr).keep ft).keep fc) input cur'
      cross small val cmd.pending left
  · rw [ite_eq_right d] at here
    rw [reference_none a.rest.ascii (mt a.rest.digit_iff.mp d)]
    exact here.syntaxError Repair.correction cmd.pending (by omega)

private theorem handlesSub : Statement.Handler.Correct .goSub P :=
  fun cmd eq src a cur _ => subCommand cmd eq src a cur

theorem directSub (cmd : Statement.Direct w env shadow) (eq : handler (body cmd.row) = .goSub) :
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesSub

theorem storedSub (cmd : Running w env shadow) (eq : handler (body cmd.row) = .goSub) :
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesSub

end GWBasic.Proofs.Text.Control.Stack
