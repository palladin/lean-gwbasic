import GWBasic.Proofs.Text.Expression.Builtin.Str.Loop

/-! The first character is chosen from the numeric sign and written separately from the digits. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}

open Temps (ptr start position plus)
open High (HasByte writeByte)
open Interactive.Entry.Reader (chars char_code)


theorem choose (h : At (n+1) textpc%L.stringDigits_28 s m) (neg : s.get .X23 = signWord v.negative)
    (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0] ∧ At (n+1) textpc%L.positiveText t u ∧
      CPU.byte (t.get .X0) = prefixByte v ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let q := s.put .X0 32
  have fq : Frame s q [.X0] := Frame.refl.put (by decide)
  obtain ⟨a,ha,ka,ea⟩ := h.step (textstep%L.stringDigits_28 s) (gas+2)
  obtain ⟨d,hd,kd,ed⟩ := ha.branch false .X23 "positiveText" textpc%L.positiveText (gas+1)
  rw [fq.reg .X23 (by decide),neg] at hd
  cases eq : v.negative with
  | false =>
    rw [eq,ite_eq_left (by decide)] at hd
    exact ⟨gas+1,q,d,by omega,fq,hd,(by rw [prefixByte,eq,get_put,ite_eq_left rfl];rfl),ka.trans kd,ea.trans ed⟩
  | true =>
    rw [eq,ite_eq_right (by decide)] at hd
    obtain ⟨u,last,k,eu⟩ := hd.step (textstep%L.stringDigits_36 q) gas
    exact ⟨gas,_,u,Nat.le_refl _,fq.put (by decide),last,(by rw [prefixByte,eq,get_put,ite_eq_left rfl];rfl),
      ka.trans (kd.trans k),ea.trans (ed.trans eu)⟩

theorem header (h : At (n+1) textpc%L.stringDigits_24 s m)
    (small : n < 256) (short : bs.length ≤ 21) (pos : s.get .X16 = ptr n)
    (len : CPU.byte (s.get .X0) = (bs.length+1).toUInt8)
    (neg : s.get .X23 = signWord v.negative) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X0] ∧ At (n+1) textpc%L.positiveText_4 t u ∧
      Filled u.data n (prefixByte v) bs 0 ∧ Kept n m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,byte,ka,_,ea⟩ := h.field small (by decide : 0 < 256) pos .X0 len (gas+4)
  have size : HasByte a.data (ptr n) (bs.length+1).toUInt8 := by simpa using byte
  obtain ⟨l,t,r,le,fr,hr,sign,kr,er⟩ := choose ha neg (gas+1)
  obtain ⟨g,rfl⟩ := splitGas l 1
  obtain ⟨u,last,first,ku,keep,eu⟩ := hr.field small (by decide : 1 < 256)
    ((fr.reg _ (by decide)).trans pos) .X0 sign g
  have p := position small
  have q := plus small (by decide : 1 < 256)
  have diff : ptr n ≠ ptr n + BitVec.ofNat 64 1 := fun e => by
    have := congrArg BitVec.toNat e;omega
  unfold Temps.start at p
  refine ⟨g,t,u,by omega,fr,last,⟨small,short,?_,first,fun i _ e => nomatch e⟩,
    (ka.trans (.upper kr)).trans ku,ea.trans (er.trans eu)⟩
  exact (keep _ diff).trans ((kr.memory _ _ (by omega) (by omega)).trans size)

end GWBasic.Proofs.Text.Expression.Builtin.Str
