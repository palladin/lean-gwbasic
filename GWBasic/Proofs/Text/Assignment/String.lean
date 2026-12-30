import GWBasic.Proofs.Text.Assignment.Commit
import GWBasic.Proofs.Text.Assignment.Loop
import GWBasic.Proofs.Text.Expression.Slot

/-! The string store maps the temporary slot to a pointer and copies exactly the stated byte count. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


verify_text L.storeString_8 .. L.storeString_12

theorem string (h : Focus w env shadow r loc lines last n xs textpc%L.storeString_8 s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (kind : sym.kind = none)
    (tag : s.get .X15 = 1) (slot : StringAt m.data (s.get .X17) x)
    (addr : s.get .X2 = .ofNat 64 pos) (enough : 1401286 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (Spec.Action.store w sym ix (.str x)) (continueAt loc lines (rest xs)))
      (Console.cycle .terminal gas (.running none m)) := by
  have short := slot.short
  obtain ⟨g,rfl⟩ := splitGas gas (5*x.length+11)
  obtain ⟨a,u,link,lr,start,ka,ea⟩ := Pointer.call h.active (dst:=textpc%L.storeString_12)
    (textstep%L.storeString_8 s) (g+5*x.length+8)
  rw [tag,ite_eq_left (by decide)] at start
  obtain ⟨b,z,fr,last,ptr,kb,eb⟩ := Pointer.compute start lr (g+5*x.length+5)
  rw [link.reg _ (by decide)] at ptr
  have fab : Frame s b regs := (link.weaken (by decide)).trans (fr.weaken (by decide))
  have before : At n textpc%L.storeString_12 b z :=
    ⟨last.here.rep,h.machine.area.upper (ka.trans kb)⟩
  obtain ⟨c,hc,kc,ec⟩ := before.step (textstep%L.storeString_12 b) (g+5*x.length+4)
  let q := b.put .X19 (b.get .X25 + (b.get .X2 <<< 0))
  have fq : Frame b q [.X19] := Frame.refl.put (by decide)
  have dst : q.get .X19 = .ofNat 64 pos := by
    rw [get_put,ite_eq_left rfl,show b.get .X25 = 0#64 from before.rep.safe.base,BitVec.zero_add,BitVec.shiftLeft_zero,
      fab.reg _ (by decide),addr]
  have k := ka.trans (kb.trans kc)
  have read : Mem.loadBytes c.data.dmem (CPU.val c.data .X17) 1 = some [x.length.toUInt8] := by
    rw [hc.rep.state.data.values]
    change Mem.loadBytes _ (q.get .X17) 1 = _
    rw [fq.reg _ (by decide),ptr]
    exact (slot.keep k).length
  obtain ⟨d,hd,kd,ed⟩ := hc.assign (r:=.X20) (v:=CPU.widen x.length.toUInt8)
    (dst:=textpc%L.copyText) (Block.byteLoad _ .X17 read) (g+5*x.length+3)
  let p := q.put .X20 (CPU.widen x.length.toUInt8)
  have fp : Frame q p [.X20] := Frame.refl.put (by decide)
  have bound := (place.bound h.active.saved).2.1
  rw [Symbol.size,kind] at bound
  have idx : p.get .X20 = .ofNat 64 x.length := by
    rw [get_put,ite_eq_left rfl,Entry.Packed.widen_nat,show x.length.toUInt8.toNat = x.length from Nat.mod_eq_of_lt short]
  obtain ⟨t,e,wr,he,ke,ee⟩ := loop (pos:=pos) hd (slot.keep (k.trans kd)) (j:=x.length)
    (by rw [dataSize];omega) (by omega)
    ((fp.reg _ (by decide)).trans ((fq.reg _ (by decide)).trans ptr)) ((fp.reg _ (by decide)).trans dst) idx g
  rw [List.take_of_length_le (by rw [dataSize];omega)] at wr
  rw [show g+(5*x.length+11)=g+5*x.length+8+3 by omega,ea,eb,ec,ed,ee,storeEq,Action.bind,Symbol.coerce,kind]
  exact commit h place endAt (.text kind (by omega : x.length ≤ 255) slot.bytes)
    (wr.before (fab.trans ((fq.weaken (by decide)).trans (fp.weaken (by decide)))))
    he (k.trans (kd.trans ke)) (by omega)

end GWBasic.Proofs.Text.Assignment
