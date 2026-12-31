import GWBasic.Proofs.Text.Terminal.Mix
import GWBasic.Proofs.Text.Terminal.Optional

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (codeSize)
open Spec (Code Datum)
open Statement (Fragment)
open Interactive.Entry.Flow (size output_append)
open Interactive.Entry (encoded encoded_append output_match)
open Spec.Text (colorCode)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {pc dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas i j a last : Nat} {b : UInt8} {q : Word} {xs : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {reg : XReg} {vs : Args} {v : Datum} {rs : List XReg}
  {fg bg : Option Nat} {base : Nat}

/-! Palette printing calls the shared decimal writer, appends the SGR terminator and returns through X8. -/

def paintText (base i : Nat) := toString (base + colorCode i) ++ "m"

theorem paint (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i < 32) (index : s.get .X3 = .ofNat 64 i) (start : s.get .X16 = .ofNat 64 base)
    (limit : base ≤ 90)
    (call : Block.atInstruction pc s = .ok (.internal,located textpc%L.palette
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (ok : addressOK codeSize dst := by decide +kernel) :
    ∃ g t b, gas ≤ g ∧ Frame s t paintRegs ∧ Ending w env shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+89) (.running none m) =
        output (encoded (paintText base i)) (Console.cycle .terminal g (.running none b)) := by
  let v := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s v [.X30] := Frame.refl.put (by decide)
  obtain ⟨a,ha,sa⟩ := h.step fr call (gas+88) plain
  obtain ⟨b,t,f,hb,link,value,sb⟩ := mix ha small ((fr.reg _ (by decide)).trans index)
    ((fr.reg _ (by decide)).trans start) (gas+81)
  have size := (paletteValue small).2.1
  obtain ⟨g,c,u,le,k,hc,sc⟩ := hb.number (dst:=textpc%L.palette_32)
    (by omega) value (textstep%L.palette_28 _) (gas+4)
  obtain ⟨q,rfl⟩ := splitGas g 4
  obtain ⟨d,y,written,hd,sd⟩ := hc.literal paletteEnd (q+1)
  have back : CPU.returnPC d .X8 = dst := by
    rw [CPU.returnPC,written.reg _ (by decide),k.reg _ (by decide)]
    change CPU.returnPC b .X8 = _
    rw [link]
    simp [v,CPU.returnPC,get_put]
  obtain ⟨z,last,se⟩ := paletteReturn hd back q ok
  have frames : Frame s d paintRegs :=
    (((fr.weaken (by decide)).trans f).trans (k.weaken (by decide))).trans (written.weaken (by decide))
  refine ⟨q,d,z,by omega,frames,last,?_⟩
  rw [sa,sb,sc,paintText,encoded_append,output_append]
  rw [show 0 + 3 * (encoded "m").length = 3 from rfl,show q+1+3=q+4 from rfl] at sd
  rw [sd,se]

/-! An omitted background leaves it unchanged. Only indices zero through seven are legal backgrounds. -/

theorem Ending.threshold {next yes no : Int64} (h : Ending w env shadow r loc lines last xs pc s m)
    (small : i ≤ 256) (value : s.get reg = .ofNat 64 i) (j : Nat) (bound : j ≤ 256)
    (cmp : Block.atInstruction pc s = .ok (.internal,located next (compared s reg (.ofNat 64 j))))
    (branch : ∀ t, Block.atInstruction next t =
      .ok (.internal,located (if t.ge then yes else no) t)) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (plain' : next ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w env shadow r loc lines last xs (if j ≤ i then yes else no)
      (compared s reg (.ofNat 64 j)) b ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨a,ha,sa⟩ := h.step (rs:=[]) Frame.refl.cmp cmp (gas+1) plain
  obtain ⟨b,hb,sb⟩ := ha.step (rs:=[]) .refl (branch _) gas plain'
  simp only [compared_ge,value,decide_eq_true_eq,word_le bound small] at hb
  exact ⟨b,hb,sa.trans sb⟩

def backgroundResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (bg : Option Nat) :=
  match bg with
  | none => success w env pending loc lines xs
  | some i =>
    if i < 8 then output (encoded ("\x1b[" ++ paintText 40 i)) (success w env pending loc lines xs)
    else failure w env pending loc

theorem background (h : Ending w env shadow r loc lines last xs textpc%L.background s m)
    (small : Small bg) (value : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400102 ≤ gas) :
    Matches (Related P) (backgroundResult w env pending loc lines xs bg)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small value (textstep%L.background _)
    (fun t => textstep%L.background_4 t) k
  rw [run]
  cases bg with
  | none => exact next.resume (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    have param : (compared s .X5 256).get .X5 = .ofNat 64 i := value
    obtain ⟨b,ha,path⟩ := next.threshold (i:=i) small.le param 8 (by decide)
      (textstep%L.background_8 _) (fun t => textstep%L.background_12 t) g
    rw [backgroundResult,path]
    split <;> rename_i valid
    · rw [ite_eq_right (by omega)] at ha
      obtain ⟨q,rfl⟩ := splitGas g 97
      obtain ⟨t,c,f,start,out⟩ := ha.literal startBG (q+91)
      obtain ⟨d,moved,sa⟩ := start.step (rs:=[.X3]) (Frame.refl.put (by decide))
        (textstep%L.background_32 _) (q+90)
      obtain ⟨e,base,sb⟩ := moved.step (rs:=[.X16]) (Frame.refl.put (by decide))
        (textstep%L.background_36 _) (q+89)
      obtain ⟨j,v,u,le,_,done,sc⟩ := paint base (dst:=textpc%L.background_44) (i:=i) (base:=40)
        (by omega) (by simp [get_put,f.reg _ (by decide : XReg.X5 ∉ [XReg.X0,.X30]),get_compared,value,code])
        (by simp [get_put]) (by decide) (textstep%L.background_40 _) q
      rw [encoded_append,output_append]
      erw [out,sa,sb,sc]
      exact output_match _ (output_match _ (done.jump (textstep%L.background_44 _) (by omega)))
    · rw [ite_eq_left (by omega)] at ha
      exact ha.illegal (by omega)

/-! Bit 3 selects the bright ANSI range. The foreground escapes are issued before checking the background index. -/

private theorem intensity (h : Ending w env shadow r loc lines last xs textpc%L.foreground s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t [.X16] ∧ Ending w env shadow r loc lines last xs textpc%L.paint t u ∧
      t.get .X16 = .ofNat 64 (colorBase i) ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X16 30
  let b := CPU.tested a .X3 8
  have cmp : b.equal = true ↔ i % 16 < 8 := by
    change (a.get .X3 &&& 8 == 0) = true ↔ _
    rw [show a.get .X3 = .ofNat 64 i by simp [a,get_put,value],(paletteValue small).2.2,decide_eq_true_eq]
  have fr : Frame s a [.X16] := Frame.refl.put (by decide)
  obtain ⟨x,first,sa⟩ := h.step fr (textstep%L.foreground _) (gas+3)
  obtain ⟨y,second,sb⟩ := first.step (rs:=[]) Frame.refl.test (textstep%L.foreground_4 _) (gas+2)
  obtain ⟨z,third,sc⟩ := second.step (rs:=[]) .refl (textstep%L.foreground_8 b) (gas+1)
  rw [sa,sb,sc]
  by_cases low : i % 16 < 8
  · rw [ite_eq_left (cmp.mpr low)] at third
    refine ⟨gas+1,b,z,by omega,fr.test,third,?_,rfl⟩
    change a.get .X16 = _
    simp [a,get_put,colorBase,low]
  · rw [ite_eq_right (mt cmp.mp low)] at third
    obtain ⟨u,last,sd⟩ := third.step (rs:=[.X16]) (Frame.refl.put (by decide)) (textstep%L.foreground_12 _) gas
    exact ⟨gas,_,u,Nat.le_refl _,fr.test.put (by decide),last,by simp [get_put,colorBase,low],sd⟩

theorem foreground (h : Ending w env shadow r loc lines last xs textpc%L.foreground s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i)
    (limit : Small bg) (back : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400195 ≤ gas) :
    Matches (Related P) (output (encoded (paintText (colorBase i) i))
      (backgroundResult w env pending loc lines xs bg)) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 4
  obtain ⟨j,t,u,le,fr,start,base,eq⟩ := intensity h small value g
  obtain ⟨k,rfl⟩ := splitGas j 89
  obtain ⟨q,v,b,lo,f,done,run⟩ := paint start (dst:=textpc%L.background) small
    ((fr.reg _ (by decide)).trans value) base (by unfold colorBase;split <;> decide) (textstep%L.paint _) k
  rw [eq,run]
  exact output_match _ (background done limit
    ((f.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans back)) (by omega))

/-! Dispatch the blink attribute before painting the foreground. An invalid background leaves the foreground output observable. -/

def blink (i : Nat) := if i ≥ 16 then "\x1b[5;" else "\x1b[25;"

def colorResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (fg bg : Option Nat) :=
  match fg with
  | none => backgroundResult w env pending loc lines xs bg
  | some i =>
    if i < 32 then output (encoded (blink i ++ paintText (colorBase i) i))
      (backgroundResult w env pending loc lines xs bg)
    else failure w env pending loc

theorem blinkMode (h : Ending w env shadow r loc lines last xs textpc%L.colorCommand_16 s m)
    (small : i < 32) (value : s.get .X3 = .ofNat 64 i)
    (limit : Small bg) (back : s.get .X5 = .ofNat 64 (code bg))
    (enough : 1400213 ≤ gas) :
    Matches (Related P) (colorResult w env pending loc lines xs (some i) bg)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.threshold (by omega) value 16 (by decide)
    (textstep%L.colorCommand_16 _) (fun t => textstep%L.colorCommand_20 t) k
  rw [run,colorResult,ite_eq_left small,encoded_append,output_append,blink]
  have fr : Frame s (compared s .X3 16) [.X0,.X30] := Frame.refl.cmp
  by_cases high : 16 ≤ i
  · rw [ite_eq_left high] at next
    rw [ite_eq_left high]
    obtain ⟨g,rfl⟩ := splitGas k 12
    obtain ⟨t,b,f,after,out⟩ := next.literal blinking g
    erw [out]
    exact output_match _ (foreground after small (((fr.trans f).reg _ (by decide)).trans value)
      limit (((fr.trans f).reg _ (by decide)).trans back) (by omega))
  · rw [ite_eq_right high] at next
    rw [ite_eq_right high]
    obtain ⟨g,rfl⟩ := splitGas k 16
    obtain ⟨t,b,f,after,out⟩ := next.literal steady (g+1)
    obtain ⟨c,last,jump⟩ := after.step (rs:=[]) .refl (textstep%L.colorCommand_64 _) g
    erw [out,jump]
    exact output_match _ (foreground last small (((fr.trans f).reg _ (by decide)).trans value)
      limit (((fr.trans f).reg _ (by decide)).trans back) (by omega))

theorem color (h : Ending w env shadow r loc lines last xs textpc%L.colorCommand s m)
    (buf : Loaded s vs) (enough : 1400217 ≤ gas) :
    Matches (Related P) (colorResult w env pending loc lines xs (field vs 0) (field vs 1))
      (Console.cycle .terminal gas (.running none m)) := by
  have small := buf.small 0
  have value := buf.first
  generalize field vs 0 = fg at small value ⊢
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional small value (textstep%L.colorCommand _)
    (fun t => textstep%L.colorCommand_4 t) k
  rw [run]
  cases fg with
  | none => exact background next (buf.small 1) buf.second (by omega)
  | some i =>
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    have param : (compared s .X3 256).get .X3 = .ofNat 64 i := value
    obtain ⟨b,ha,path⟩ := next.threshold (i:=i) small.le param 32 (by decide)
      (textstep%L.colorCommand_8 _) (fun t => textstep%L.colorCommand_12 t) g
    rw [path]
    by_cases valid : i < 32
    · rw [ite_eq_right (by omega)] at ha
      exact blinkMode ha valid value (buf.small 1) buf.second (by omega)
    · rw [ite_eq_left (by omega)] at ha
      rw [colorResult,ite_eq_right valid]
      exact ha.illegal (by omega)

end GWBasic.Proofs.Text.Terminal
