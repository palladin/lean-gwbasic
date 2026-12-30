import GWBasic.Proofs.Text.NumericInput.Buffer

/-! X3 walks the names and X4 the reply. The two register swaps let both readers use X4. X2 keeps the chosen variable address while the value is decoded. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)

verify_text L.inputField .. L.inputField_36

private theorem targetName (h : PairAt last stop xs ys s) (src : Names r xs tail names) :
    ∃ k t ds i kind rest, k + 5*size ds ≤ 34 + 5*size xs ∧
      Path k textpc%L.inputField s textpc%L.inputField_20 t ∧
      Frame s t pairRegs ∧ Cursor last (packed ds) t ∧ Buffer last ds t ∧ size ds < size xs ∧
      names = name i kind :: rest ∧ Remaining r tail ds rest ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (positionOf stop ys) := by
  let a := ((s.put .X0 (s.get .X4)).put .X4 (s.get .X3)).put .X3 (s.get .X4)
  have fa : Frame s a [.X0,.X4,.X3] := by unfold a;keep_registers
  have swap : Path 3 textpc%L.inputField s textpc%L.inputField_12 a := by
    have path := steps% L.inputField .. L.inputField_8 from s
    simp only [get_put,ite_true,reduceCtorEq,ite_false] at path
    exact path
  obtain ⟨b,step,fb,cur⟩ := skip (dst:=textpc%L.inputField_16) src.tokens
    ((h.program.same fa.mem).ptr (by simp [a,get_put,h.target])) (textstep%L.inputField_12 a)
  obtain ⟨k,t,ds,i,kind,le,ft,ptr,read,addr,_,run⟩ := Scalar.read (dst:=textpc%L.inputField_20)
    src.input cur src.letter (textstep%L.inputField_16 _)
  have len := src.tokens.length
  have lt := read.used.bytes
  obtain ⟨rest,eq,r⟩ := src.restOf read
  have fr : Frame s t pairRegs := ((fa.weaken (by decide)).trans
    (fb.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨_,t,ds,i,kind,rest,?_,(swap.add step).add (Path.ofZero run),fr,ptr,
    ⟨ptr.fits,by have := h.program.lo;omega,ptr.data⟩,by omega,eq,r,addr,?_⟩
  · omega
  rw [ft.reg _ (by decide),fb.reg _ (by decide)]
  simp [a,get_put,h.field]

theorem pair (h : PairAt last stop xs ys s) (src : Names r xs tail names) (pass : passId s) :
    ∃ k t ds i kind rest, k + 5*size ds ≤ 44 + 5*size xs ∧
      Path k textpc%L.inputField s textpc%L.inputField_40 t ∧
      Frame s t pairRegs ∧ Buffer last ds t ∧ size ds < size xs ∧
      names = name i kind :: rest ∧ Remaining r tail ds rest ∧
      t.get .X2 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (positionOf last ds) ∧
      Reading (476 + cost ys) stop textpc%L.inputField_40 t (Spec.field (unpack ys)) := by
  obtain ⟨k,b,ds,i,kind,rest,le,path,fb,ptr,buf,lt,eq,r,addr,pos⟩ := targetName h src
  let a := (((b.put .X2 (b.get .X19)).put .X0 (b.get .X4)).put .X4 (b.get .X3)).put .X3 (b.get .X4)
  have fa : Frame b a [.X2,.X0,.X4,.X3] := by unfold a;keep_registers
  have swap : Path 4 textpc%L.inputField_20 b textpc%L.inputField_36 a := by
    have run := steps% L.inputField_20 .. L.inputField_32 from b
    simp only [get_put,ite_true,reduceCtorEq,ite_false] at run
    exact run
  obtain ⟨t,run,ft,atField⟩ := skip (dst:=textpc%L.inputField_40) h.source.tokens
    ((h.data.same (fa.mem.trans fb.mem)).ptr (by simp [a,get_put,pos])) (textstep%L.inputField_36 a)
  rw [h.source.skip] at atField
  rw [h.source.leading] at run
  have fr := (fb.trans (fa.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨_,t,ds,i,kind,rest,?_,(path.add swap).add run,fr,buf.same (ft.mem.trans fa.mem),
    lt,eq,r,?_,?_,readField h.source atField (passKeep pass fr)⟩
  · omega
  · rw [ft.reg _ (by decide)];simp [a,get_put,addr]
  · rw [ft.reg _ (by decide)];simp only [a,get_put,ite_true,ptr.ptr];rfl

end GWBasic.Proofs.Text.NumericInput
