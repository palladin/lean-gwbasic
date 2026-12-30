import GWBasic.Proofs.Text.Expression.Binary.Strings.Relation

/-! Return the BASIC truth value for every relation and pair of strings. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Strings

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared byte_widen)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code)
open Spec.Expression (Infix)
open Spec.Session (perform)
open High (Mapped HasByte writeByte)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {p q : Word} {b : UInt8} {x y : String} {op : Infix}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}

variable {cs ds : List Char} {c f : Char} {o : Ordering}


open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Arithmetic.Comparison (stringRelation)
open Interactive.Entry.Packed (Holds)

verify_text L.stringRelation .. L.stringRelation_4

theorem beginScan (h : At n textpc%L.stringRelation s m) (pair : Pair a n s m.data x y)
    (gas : Nat) :
    ∃ t u, Frame s t [.X5,.X8] ∧ At n textpc%L.compareBytes t u ∧
      Scan t u.data (s.get .X17) (s.get .X16) 0 x.toList y.toList ∧
      t.get .X5 = s.get .X8 ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := s.put .X5 (s.get .X8)
  let t := c.put .X8 0
  have run := (silent (gas := 1) (textstep%L.stringRelation s)).trans
    (silent (gas := 0) (textstep%L.stringRelation_4 c))
  obtain ⟨u,last,k,eq⟩ := h.path run gas
  have fr : Frame s t [.X5,.X8] := by unfold t c;keep_registers
  refine ⟨t,u,fr,last,⟨suffix (pair.left.keep k),suffix (pair.right.keep k),?_,
    (fr.reg _ (by decide)).trans pair.dest,(fr.reg _ (by decide)).trans pair.src,?_,?_⟩,?_,k,eq⟩
  · simp [t,get_put]
  · rw [fr.reg _ (by decide),pair.len,String.length_toList,Nat.zero_add]
  · rw [fr.reg _ (by decide),pair.size,String.length_toList,Nat.zero_add]
  · simp [t,c,get_put]

theorem comparison (h : Top w env shadow r loc lines last dst st n xs textpc%L.stringRelation s m)
    (pair : Pair st.floor n s m.data x y) (tag : s.get .X8 = CPU.widen (byte (.arithmetic (.test rel))))
    (enough : budget st xs + 2824 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Expression.apply (.arithmetic (.test rel)) (.str x) (.str y)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have short : x.toList.length < 256 := by rw [String.length_toList];exact pair.left.short
  obtain ⟨j,rfl⟩ := splitGas gas (11*x.toList.length+4+2)
  obtain ⟨c,b,fc,hb,scan,reg,kb,one⟩ := beginScan h.machine pair (j+11*x.toList.length+4)
  obtain ⟨i,t,u,le,ft,last,upper,two⟩ := compareBytes hb scan j
  have top := (h.move fc hb kb).move ft last upper
  have code := (ft.reg .X5 (by decide)).trans (reg.trans tag)
  rw [String.compare_toList_toList] at top
  have dec := stringRelation (compare x y) code (by omega : budget st xs+13 ≤ i)
  rw [←Nat.add_assoc,←Nat.add_assoc,one,two]
  cases dec with
  | @ok g v lo fv held path =>
    have final : region.cut textpc%L.atomReady = true := by decide +kernel
    obtain ⟨z,rep,kept,_,same⟩ := Block.reaches (region := region) top.machine.rep
      (path.trans (Block.exit final g v))
    have endAt : At n textpc%L.atomReady v z := ⟨rep,top.machine.area.upper kept⟩
    rw [same]
    exact cont (top.move fv endAt kept) ⟨.num held,fun _ => nofun⟩ lo

end GWBasic.Proofs.Text.Expression.Binary.Strings
