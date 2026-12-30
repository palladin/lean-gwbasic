import GWBasic.Proofs.Text.Expression.Symbols.ReadNumber
import GWBasic.Proofs.Text.Expression.Symbols.CopyLoop

/-! Read a string variable into a fresh slot, keeping every earlier temporary alive. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Temps (ptr plus position)
open High (HasByte writeByte)
variable {x : String}


verify_text L.readString .. L.readString_4

abbrev copied : List XReg := .X19 :: .X20 :: Temps.allocated

theorem readString (h : Top w env shadow r loc lines last dst st n xs textpc%L.readVariable_4 s m)
    (len : s.get .X15 = 1) (pos : s.get .X19 = .ofNat 64 i)
    (fit : i+256 ≤ 65536) (short : x.length ≤ 255) (chars : ∀ c ∈ x.toList, c.toNat ≤ 255)
    (buf : bytesAt s i (Copy.data x)) (room : n+1+(args xs).length ≤ 255) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st (n+1) xs textpc%L.atomReady t u ∧
      ValueAt st.floor (n+1) t u.data (.str x) ∧
      Console.cycle .terminal (gas+5*x.length+18) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let g := gas+5*x.length+3
  have small : n < 256 := by omega
  let a := compared s .X15 1
  have fa : Frame s a [] := Frame.refl.cmp
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.readVariable_4 s) (g+14)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.readVariable_8 a) (g+13)
  rw [ite_eq_left (by rw [show a = compared s .X15 1 from rfl,compared_eq,len];decide)] at hd
  obtain ⟨q,y,fq,hy,idx,dest,tag,_,ky,ey⟩ := Temps.call hd small (dst:=textpc%L.readString_4)
    (textstep%L.readString _) (g+2)
  obtain ⟨z,hz,kz,ez⟩ := hy.step (textstep%L.readString_4 _) (g+1)
  have p : q.get .X25 + (q.get .X19 <<< 0) = .ofNat 64 i := by
    have this : q.get .X25 = 0 := hy.rep.safe.base
    simp [this,fq.reg .X19 (by decide),a,get_compared,pos]
  rw [p] at hz
  let v := q.put .X19 (.ofNat 64 i)
  have fv : Frame s v copied :=
    ((fa.weaken (by decide)).trans (fq.weaken (by decide))).put (by decide)
  have data : CPU.DataRep v z.data := hz.rep.state.data.pc v.pc
  have read := data.mem (.ofNat 64 i) (by rw [BitVec.toNat_ofNat];omega)
  have first : s.read (.ofNat 64 i) = x.length.toUInt8 := (bytesAt.cons.mp buf).1
  have read' : Mem.loadBytes z.data.dmem (CPU.val z.data .X19) 1 = some [x.length.toUInt8] := by
    rw [data.values,get_put,ite_eq_left rfl,read]
    rw [CPU.State.read,small_mask (by omega : i < 65536)] at first
    rw [show v.mem = s.mem from fv.mem,first]
  obtain ⟨e,he,ke,ee⟩ := hz.assign (r:=.X20) (by exact Block.byteLoad .X20 .X19 read') g
  let l := v.put .X20 (CPU.widen x.length.toUInt8)
  have fl : Frame s l copied := fv.put (by decide)
  have span : Copy.Span l e.data n i x x.length := by
    refine ⟨⟨small,short,chars,?_⟩,fit,by rw [Copy.length];omega,buf.same fl.mem,?_,?_,?_⟩
    · intro j lt le;rw [Copy.length] at lt;omega
    · simp [l,v,get_put]
    · simp [l,v,get_put,dest]
    · rw [get_put,ite_eq_left rfl];rw [Entry.Packed.widen_nat,show x.length.toUInt8.toNat = x.length from Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,u,ft,last',slot,ku,eu⟩ := Copy.loop he span gas
  have fr := fl.trans (ft.weaken (by decide))
  have k := (((Kept.upper (kb.trans kd)).trans ky).trans (.upper (kz.trans ke))).trans ku
  have index : t.get .X17 = .ofNat 64 n := by rw [ft.reg _ (by decide)];simp [get_put,idx]
  have code : t.get .X15 = 1 := by rw [ft.reg _ (by decide)];simp [get_put,tag]
  refine ⟨t,u,h.advance fr last' k h.input (Control.Reference.keep h.cursor fr) room,
    ⟨.str code ?_,?_⟩,eb.trans (ed.trans (ey.trans (ez.trans (ee.trans eu))))⟩
  · rw [index];exact slot
  · intro str _;rw [index,BitVec.toNat_ofNat];have := h.stack.floor;omega

end GWBasic.Proofs.Text.Expression.Symbols
