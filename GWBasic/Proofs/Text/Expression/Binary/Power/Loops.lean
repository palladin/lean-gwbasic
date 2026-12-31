import GWBasic.Proofs.Text.Expression.Binary.Power.Conclusion
import GWBasic.Proofs.Interactive.Division.Zero
import GWBasic.Proofs.Text.Expression.Binary.Delivery
import GWBasic.Proofs.Text.Expression.Binary.Power.Underflow
import GWBasic.Proofs.Text.Expression.Calls.Recover
import GWBasic.Proofs.Text.Expression.Binary.Power.Fraction

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Temps (At)
open Spec (Datum Code Value Evaluation)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {op : Infix} {w shadow : Spec.Workspace} {env : Runtime}
  {loc : Option Nat} {lines : List Spec.Line} {last : Nat} {st : Stack} {r : Statement.Fragment}
  {xs : Code} {pending : Spec.Pending} {P : Invariant} {k : Action.Done Datum}

/-! Emit the overflow diagnostic and saturate the result using the same routine as addition. -/

section
open Spec.Power
open Interactive.Entry.Packed (signWord)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome)

variable {neg : Bool}

verify_text L.powerOverflow_80 .. L.powerOverflow_80

private theorem message : Entry.Scan.Extended.Message textpc%L.powerOverflow textpc%L.powerOverflow_80
    "Overflow\r\n".toUTF8.data.toList := by emit_scan_bytes

theorem warning (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord neg)
    (lo : need+40 ≤ gas) : Outcome s (scanRun gas textpc%L.powerOverflow s) need
      (.overflow (.ok (Spec.MBF.largest .single neg))) := by
  obtain ⟨j,rfl⟩ := splitGas gas 40
  obtain ⟨u,fr,out⟩ := message.frame s (j+10)
  obtain ⟨g,t,fuel,run,ft,col,val⟩ := Entry.Scan.Extended.Arithmetic.saturate (p := .single)
    ((fr.reg _ (by decide)).trans tag) ((fr.reg _ (by decide)).trans sign) j
  rw [scanStep (textstep%L.powerOverflow_80 _),run] at out
  exact .warning (g := g) (budget := need) (by omega) ((fr.weaken (by decide)).trans ft) col val out

theorem zero (tag : s.get .X15 = 4)
    (lo : need+4 ≤ gas) : Outcome s (scanRun gas textpc%L.sumZero s) need
      (.ok (.zero .single)) := by
  have path := Entry.Scan.Extended.Arithmetic.zero (p := .single) tag false lo
  change Entry.Scan.Extended.Arithmetic.Done _ _ _ (Value.zero .single,false) at path
  cases path with
  | ok low fr val step => exact .ok low fr val step

end

/-! Return a computed power to the enclosing expression or deliver the exact diagnostic. -/

section
open Spec.Power

variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}

theorem deliver (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m) (exit : Exit pc s ans)
    (enough : budget st xs + 65 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated ans) k)
      (Console.cycle .terminal gas (.running none m)) := by
  cases exit with
  | ok val => exact cont h ⟨.num val,fun _ => nofun⟩ (by omega)
  | illegal => exact h.active.fail repair .illegal pending (by unfold budget at enough;omega)
  | zero tag => exact delivery repair pending k h (zero tag (by omega)) cont
  | warn tag sign => exact delivery repair pending k h (warning tag sign (by omega)) cont
  | divide tag sign =>
    exact delivery repair pending k h (Entry.Scan.Extended.Arithmetic.byZero
      (p := .single) (neg := false) tag sign enough) cont

theorem Concludes.run (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m) (path : Concludes cost pc s ans)
    (enough : budget st xs + cost + 65 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated ans) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ep,t,fr,q,exit⟩ := path
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,atEnd,upper,eq⟩ := h.machine.walk q i
  rw [eq]
  exact deliver repair pending k (h.move fr atEnd upper) exit (by omega) cont

end

/-! Follow the real-power routine inside its 32-byte frame, until the stack is restored and it reaches a result or diagnostic. -/

section
open Calls (Space)
open Spec.Power
open Interactive.Entry.Scan.Extended.Arithmetic (regs)

variable {p : Nat} {rs : List XReg} {ans : Evaluation Value} {cost : Nat}

def Run (n p need gas : Nat) (pc : Int64) (s : CPU.State) (m : MachineState) (ans : Evaluation Value) :=
  At n pc s m ∧ ∃ g dst t u, need ≤ g ∧ Frame s t regs ∧ At n dst t u ∧ Space u.data (p+32) ∧
    Calls.Preserved (p+32) m.data u.data ∧ Exit dst t ans ∧
    Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u)

theorem Run.before {g : Nat} (last : Run n p need g dst t u ans)
    (start : At n pc s m) (fr : Frame s t rs) (high : Calls.Preserved (p+32) m.data u.data)
    (eq : Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u))
    (sub : rs ⊆ regs := by decide) : Run n p need gas pc s m ans := by
  obtain ⟨_,j,ep,v,w,le,ft,out,sp,k,h,e⟩ := last
  exact ⟨start,_,_,_,_,le,(fr.weaken sub).trans ft,out,sp,high.trans k,h,eq.trans e⟩

theorem Run.finish (h : At n pc s m) (sp : Space m.data (p+32)) (path : Concludes cost pc s ans)
    (enough : need+cost ≤ gas) : Run n p need gas pc s m ans := by
  obtain ⟨ep,t,fr,q,exit⟩ := path
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,h',kept,eq⟩ := h.walk q i
  exact ⟨h,_,_,_,_,by omega,fr,h',sp.keep kept,.upper kept,exit,eq⟩

theorem Run.release (h : At n pc s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (path : Concludes cost (pc+4) s ans) (enough : need+cost+1 ≤ gas)
    (op : ImageIndex.opcode pc = Calls.pop 32 := by rfl)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (next : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) : Run n p need gas pc s m ans := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨u,ht,sp',k,_,eq⟩ := Calls.adjust (cap := p+32) h sp (by have := sp.lower;omega) hi
    (by have := sp.aligned;omega) (by rw [op];exact Calls.add sp 32 pc) i bound next (by rw [op];exact nofun)
  exact (Run.finish ht sp' path (need := need) (gas := i) (by omega)).before h
    (Frame.refl (rs := regs)) k eq

end

/-! Combine the two bounded loops with the reload of the original base and the final sign and scale conversion. -/

open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (signWord)
open Interactive.Entry.Scan.Extended.Arithmetic (regs)

variable {p count bits : Nat} {base acc : Spec.Power.Binary} {neg : Bool}

def answer (base : Spec.Power.Binary) (count bits : Nat) (neg inv : Bool) :=
  let v := whole base count ⟨2^63,0⟩
  let v := if bits = 0 then v else fraction bits 32 base v
  toSingle neg (if inv then reciprocal v else v)

variable {inv : Bool}

theorem completed (h : At n textpc%L.powerReady s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (value : Acc s acc) (fit : Fits (2^40) acc) (sign : s.get .X23 = signWord neg)
    (flag : Slot m.data (p+24) (signWord inv)) (enough : need+599 ≤ gas) :
    Run n p need gas textpc%L.powerReady s m (toSingle neg (if inv then reciprocal acc else acc)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 1
  obtain ⟨b,hb,k,eq⟩ := Calls.one h sp .X3 24 flag i
  have f : Frame s (s.put .X3 (signWord inv)) [.X3] := Frame.refl.put (by decide)
  have path := finishReal (inv := inv) fit (value.frame f) (by simp [get_put]) ((f.reg _ (by decide)).trans sign)
  exact (Run.release hb (sp.keep k) hi path (need := need) (gas := i) (by omega)).before h f (.upper k) eq

theorem fractional (h : At n textpc%L.powerFraction s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (fit : Fits 128 base) (lo : count ≤ 2^32) (small : bits < 2^32)
    (value : Acc s (whole base count ⟨2^63,0⟩)) (part : (s.get .X3).toNat = bits)
    (sign : s.get .X23 = signWord neg) (flag : Slot m.data (p+24) (signWord inv))
    (l : Slot m.data p (man base)) (r : Slot m.data (p+8) (exp base)) (enough : need+23866 ≤ gas) :
    Run n p need gas textpc%L.powerFraction s m (answer base count bits neg inv) := by
  obtain ⟨i,rfl⟩ := splitGas gas 23267
  obtain ⟨b,hb,k,eq⟩ := Calls.two h sp .X17 .X14 0 l r (i+23266)
  let v := (s.put .X17 (man base)).put .X14 (exp base)
  have f : Frame s v [.X17,.X14] := by unfold v;keep_registers
  have rhs : Factor v base := by constructor <;> simp [v,get_put]
  obtain ⟨t,fr,val,path⟩ := Fraction.run (fit.whole one count).normal fit (value.frame f) rhs
    (by rw [f.reg _ (by decide),part]) small
  obtain ⟨g,u,le,after,k',eq'⟩ := hb.walk path i
  have ft : Frame s t regs := (f.weaken (by decide)).trans (fr.weaken (by decide))
  have mem := k.trans k'
  have := sp.lower
  exact (completed after (sp.keep mem) hi val (complete fit count bits lo)
    ((fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans sign)) (flag.keep (by omega) mem) (need := need) (gas := g) (by omega)).before
    h ft (.upper mem) (eq.trans eq')

theorem loops (h : At n textpc%L.powerInteger s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (fit : Fits 128 base) (lo : count ≤ 2^32) (small : bits < 2^32)
    (init : Acc s ⟨2^63,0⟩) (rhs : Factor s base) (val : (s.get .X7).toNat = count)
    (part : (s.get .X3).toNat = bits) (sign : s.get .X23 = signWord neg)
    (flag : Slot m.data (p+24) (signWord inv)) (l : Slot m.data p (man base))
    (r : Slot m.data (p+8) (exp base)) (enough : need+24560 ≤ gas) :
    Run n p need gas textpc%L.powerInteger s m (answer base count bits neg inv) := by
  obtain ⟨i,rfl⟩ := splitGas gas 694
  obtain ⟨t,fr,acc,path⟩ := wholeLoop one.normal fit.normal init rhs val (i := 33) (by omega)
  obtain ⟨g,u,le,after,k,eq⟩ := h.walk path i
  have := sp.lower
  exact (fractional after (sp.keep k) hi fit lo small acc (by rw [fr.reg _ (by decide),part])
    ((fr.reg _ (by decide)).trans sign) (flag.keep (by omega) k) (l.keep (by omega) k)
    (r.keep (by omega) k) (need := need) (gas := g) (by omega)).before h fr (.upper k) eq

end GWBasic.Proofs.Text.Expression.Binary.Power
