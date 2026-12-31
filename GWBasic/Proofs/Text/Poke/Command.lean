import GWBasic.Proofs.Text.Poke.Select
import GWBasic.Proofs.Text.Evaluation.Atom
import GWBasic.Proofs.Text.Evaluation.Check
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Poke

open Expression
open Core AArch64 Interactive
open Control (Active Tail Tokens SourceAt)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (Shape head splitArgs split_spaces space_free)
open Statement (Fragment normalized handler body Command Cursor)
open Spec (Code spaces Datum)
open Record (unpack)
open Temps (Count skipCost)
open Spec.Session (perform lift)
open Screen (mark)
open Evaluation

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n need : Nat} {v : Datum}
  {pending : Spec.Pending} {k : Success} {b : UInt8} {raw : Code} {rs : List XReg} {off : Nat}
  {tail : Code}

/-! Unroll POKE in the same order as the actions of the specification. -/

def data (loc : Option Nat) (lines : List Spec.Line) (tail : Code) (off : Nat) : Success :=
  fun env st pair => perform .terminal st loc env (pair.1.natural 255)
    (fun env st byte => write loc lines tail off byte.toUInt8 env st pair.2)

def comma (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail xs : Code) : Action.Done Int :=
  fun env st z =>
    match xs with
    | .char ',' :: raw => perform .terminal st loc env (Spec.Expression.read w raw)
        (data loc lines tail z.toInt16.toUInt16.toNat)
    | _ => lift env (Spec.report .terminal st loc .syntaxError)

def address (w : Spec.Workspace) (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Success :=
  fun env st pair => perform .terminal st loc env pair.1.integer (comma w loc lines tail pair.2)

def run (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Session.setup "POKE" w (args xs))
    (resume loc lines (rest xs))

theorem source :
    run w env pending loc lines xs =
    perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
      (address w loc lines (rest xs)) := by
  rw [run,Spec.Session.setup]
  dsimp only
  rw [Action.bind]
  congr 1
  funext e st pair
  obtain ⟨v,ys⟩ := pair
  dsimp only [address]
  rw [Action.bind]
  congr 1
  funext u after z
  dsimp only [comma]
  split
  · rename_i ts
    simp only [Action.bind,Action.environment]
    congr 1
    funext en s value
    obtain ⟨byte,tail⟩ := value
    dsimp only [data]
    congr 1
    funext env t b
    simp only [write,Guest.erase,Spec.Action.expect,decide_eq_true_eq]
    split
    · rename_i yes
      refine Eq.trans ?_ (ite_eq_left yes).symm
      simp only [Action.pure,Action.modifyEnv]
      exact checkEnd (xs:=tail) t
    · rename_i no
      exact (ite_eq_right no).symm
  · rename_i no
    split
    · exact (no _ rfl).elim
    · rfl

/-! The second argument may call functions and poll the keyboard. Its caller retains the offset in X2. -/

theorem find (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_36 s m)
    (addr : s.get .X2 = .ofNat 64 off) (small : off < 65536)
    (val : CPU.byte (s.get .X17) = b) (enough : 2003610 ≤ gas) :
    Matches (Related P) (write loc lines (rest xs) off b env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3596
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.pokeCommand_36 s) (j+3595)
  let t := s.put .X30 textpc%L.pokeCommand_40
  have link : CPU.returnPC t .X30 = textpc%L.pokeCommand_40 := by
    unfold CPU.returnPC t;rw [get_put,ite_eq_left rfl];rfl
  have f : Frame s t [.X30] := Frame.refl.put (by decide)
  have before := h.move f ha ka
  obtain ⟨g,y,u,ge,fy,hu,ku,found,eu⟩ := Guest.find (s:=t) ha before.active.saved.variables
    before.active.saved.persistent.guest ((f.reg _ (by decide)).trans addr) small j
  rw [link] at hu
  rw [ea,eu]
  exact select (before.move fy hu ku) found
    (by rw [fy.reg _ (by decide),f.reg _ (by decide)];exact val) (by omega)

theorem readData (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_28 s m)
    (addr : s.get .X2 = .ofNat 64 off) (small : off < 65536)
    (trim : spaces raw = args xs) (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.read w raw) (data loc lines (rest xs) off))
      (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atom h pending _ trim (dst:=textpc%L.pokeCommand_32) (textstep%L.pokeCommand_28 _) enough
  intro e ys t u k v g used top result pay
  rw [←used.next]
  dsimp only [data]
  apply Coercion.byteCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.pokeCommand_36) (textstep%L.pokeCommand_32 _) (need:=2003610)
    (by unfold budget at pay;omega) (by decide)
  intro z a i j ready val limit low
  exact find (focus ready) ((ready.saved.reg _ rfl).trans addr) small
    (by rw [val,←Builtin.widen i (by omega),Interactive.Entry.byte_widen]) low

/-! Coerce the offset before the comma and before any effects of evaluating the byte. -/

theorem separator (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_12 s m)
    (z : Int16) (addr : s.get .X17 = .ofNat 64 z.toUInt16.toNat)
    (low : budget {} xs ≤ gas+430) :
    Matches (Related P) (comma w loc lines (rest xs) (args xs) env (env.state w pending) z.toInt)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2 (by unfold budget at low;omega)
  obtain ⟨t,u,fr,hf,eq⟩ := h.require 44 textpc%L.pokeCommand_20
    (textstep%L.pokeCommand_12 _) (fun a => textstep%L.pokeCommand_16 a) j
  rw [eq]
  by_cases test : head xs = 44
  · rw [ite_eq_left test] at hf
    obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol hf.input.toTail.toTokens test
    obtain ⟨input,ate,first⟩ := hf.input.punct (by decide)
    have price := Calls.price {} hf.input ate
    obtain ⟨i,rfl⟩ := splitGas j (skipCost ts+1)
    obtain ⟨b,hb,kb,eb⟩ := hf.machine.step (textstep%L.pokeCommand_20 _) (i+skipCost ts)
    have next := hf.move (rs:=[.X2]) (Frame.refl.put (by decide)) hb kb
    obtain ⟨q,d,fq,ha,path⟩ := next.advance input ate (dst:=textpc%L.pokeCommand_28)
      (textstep%L.pokeCommand_24 _) i
    rw [←Nat.add_assoc i,eb,path,first,←ate.next,comma,Binary.Logic.integer]
    exact readData ha (by rw [fq.reg _ (by decide),get_put,ite_eq_left rfl,
      fr.reg _ (by decide),addr]) z.toUInt16.toNat_lt (trimmed hf.input.toTail.toTokens.tail).symm (by omega)
  rw [ite_eq_right test] at hf
  have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr test
  unfold comma
  split
  · rename_i eq;exact (no ⟨_,eq⟩).elim
  exact hf.active.syntaxError Control.Repair.correction pending (by unfold budget at low;omega)

theorem read (h : Focus w env shadow r loc lines last n xs textpc%L.pokeCommand_4 s m)
    (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (run w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  rw [source]
  apply Evaluation.atom h pending _ h.input.spaces (dst:=textpc%L.pokeCommand_8)
    (textstep%L.pokeCommand_4 _) enough
  intro e ys t u k v g used top result pay
  change budget {} ys ≤ g + 41 at pay
  rw [←used.next]
  dsimp only [address]
  apply Coercion.wordCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.pokeCommand_12) (textstep%L.pokeCommand_8 _) (need:=g-381)
    (by unfold budget at pay;omega) (by unfold budget at pay;omega)
  intro z a i j ready val low
  exact separator (focus ready) i val (by omega)

/-! The POKE command in direct and stored programs. -/

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 159 :: xs)
    (a : Tokens xs) : cmd.spec = run w env cmd.pending cmd.loc cmd.following
      (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "POKE" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "POKE".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "POKE" ++ unpack xs) =
      (Statement.spelling "POKE" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "POKE" ++ (splitArgs (unpack xs)).1) =
    ("POKE",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .poke)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.pokeCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 159
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "POKE" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=159) cur scratch
    (dst:=textpc%L.pokeCommand_4) (textstep%L.pokeCommand _) j
  rw [eq]
  exact read h (Nat.le_trans (Evaluation.bound input) (by omega))

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .poke) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .poke) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

end GWBasic.Proofs.Text.Poke
