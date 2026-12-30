import GWBasic.Proofs.Text.Terminal.Escapes

/-! The zero-filled width word denotes 80 columns. Subsequent WIDTH calls store the actual value. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}


theorem widthBound (h : Persistent env d) : env.width ≤ 80 := by
  rcases h.width with ⟨eq,_⟩|⟨eq,_⟩ <;> omega

def Width (d : MachineData) (cols : Nat) :=
  ∃ j, HasWord d 65960 j ∧
    (cols = 80 ∧ j = 0 ∨ (cols = 40 ∨ cols = 80) ∧ j = cols)

theorem widthOf (h : Persistent env d) : Width d env.width := by
  rcases h.width with ⟨size,e⟩|⟨size,e⟩
  · exact ⟨_,e,.inl ⟨size,rfl⟩⟩
  · exact ⟨_,e,.inr ⟨size,rfl⟩⟩

theorem Width.keep (h : Width d i) (k : CPU.PreservesUpper d e) : Width e i := by
  obtain ⟨j,w,ok⟩ := h
  exact ⟨j,w.keep (.upper k) (by unfold StableRange;decide),ok⟩

private theorem readWidthTail (h : Block.Represents (located textpc%L.textWidth_4 s) m)
    (link : CPU.returnPC s .X30 = dst)
    (value : (i = 80 ∧ s.get .X22 = 0) ∨
      ((i = 40 ∨ i = 80) ∧ s.get .X22 = .ofNat 64 i)) (gas : Nat) :
    ∃ g t b, gas ≤ g ∧ Block.Represents (located dst t) b ∧ Frame s t [.X22] ∧
      t.get .X22 = .ofNat 64 i ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal g (.running none b) := by
  rcases value with ⟨eq,zero⟩|⟨range,val⟩
  · let t := s.put .X22 80
    have fr : Frame s t [.X22] := Frame.refl.put (by decide)
    have path : exec 3 textpc%L.textWidth_4 s = exec 0 dst t := by
      rw [more (textstep%L.textWidth_4 _),zero,ite_eq_right (by decide),
        more (textstep%L.textWidth_8 _),more (textstep%L.widthSet _)]
      have back : CPU.returnPC t .X30 = dst := by
        rw [CPU.returnPC,fr.reg _ (by decide)];exact link
      rw [back]
    obtain ⟨b,next,k,eq'⟩ := Block.silent h path gas
    exact ⟨_,_,_,Nat.le_refl _,next,fr,by simp [eq,t,get_put],k,eq'⟩
  · have nz : (s.get .X22 != 0) = true := by
      rw [val]
      rcases range with eq|eq <;> rw [eq] <;> decide
    have path : exec 2 textpc%L.textWidth_4 s = exec 0 dst s := by
      rw [more (textstep%L.textWidth_4 _),ite_eq_left nz,more (textstep%L.widthSet _),link]
    obtain ⟨b,next,k,eq⟩ := Block.silent h path (gas+1)
    exact ⟨gas+1,_,_,by omega,next,.refl,val,k,eq⟩

theorem widthCall (rep : Block.Represents (located pc s) m) (base : m.data.regs.X26 = 65536)
    (config : Width m.data i)
    (call : Block.atInstruction pc s = .ok (.internal,located textpc%L.textWidth
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Block.Represents (located dst t) b ∧ Frame s t [.X22,.X30] ∧
      t.get .X22 = .ofNat 64 i ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none b) := by
  have fr : Frame s (s.put .X30 dst.toUInt64.toBitVec) [.X22,.X30] := Frame.refl.put (by decide)
  obtain ⟨a,step,ha,ka⟩ := Block.single rep plain call
  obtain ⟨j,word,ok⟩ := config.keep ka
  obtain ⟨hb,kb,sb⟩ := Block.assigned ha (r:=.X22) (dst:=textpc%L.textWidth_4)
    (rawLoad (off:=424) (ka.base.trans base) (by decide) .X22 word) (gas+3)
  obtain ⟨g,t,c,le,last,f,num,kc,sc⟩ := readWidthTail hb (dst:=dst) (i:=i)
    (by simp [CPU.returnPC,get_put]) (by
      rcases ok with ⟨size,val⟩|⟨size,val⟩
      · exact .inl ⟨size,by simp [get_put,val]⟩
      · exact .inr ⟨size,by simp [get_put,val]⟩) gas
  exact ⟨g,t,c,le,last,(fr.put (by decide)).trans (f.weaken (by decide)),num,ka.trans (kb.trans kc),(Statement.internal_cycle step _).trans (sb.trans sc)⟩

theorem readWidth (h : Active w env shadow loc lines pc s m)
    (call : Block.atInstruction pc s = .ok (.internal,located textpc%L.textWidth
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Active w env shadow loc lines dst t b ∧ Frame s t [.X22,.X30] ∧
      t.get .X22 = .ofNat 64 env.width ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none b) := by
  obtain ⟨g,t,b,le,last,fr,num,k,eq⟩ :=
    widthCall h.here.rep h.here.base (widthOf h.saved.persistent) call gas plain
  exact ⟨g,t,b,le,h.keep fr (h.toLive.move fr last k),fr,num,eq⟩

end GWBasic.Proofs.Text.Terminal
