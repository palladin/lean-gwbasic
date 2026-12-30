import GWBasic.Proofs.Text.Expression.Builtin.Context

/-! Save the caller, skip the function keyword, and select the dollar suffix check. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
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

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)

open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry hiding exec more

private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])


verify_text L.callFunction_16 .. L.callFunction_52

private def suffix : List Test.Case := [
  ⟨.eq,200,textpc%L.stringSuffix⟩,⟨.eq,201,textpc%L.stringSuffix⟩,
  ⟨.eq,206,textpc%L.stringSuffix⟩,⟨.ne,208,textpc%L.functionOpen⟩]

private theorem checks : Test.Checks exec .X3 textpc%L.stringSuffix textpc%L.callFunction_24 suffix := by
  text_chain L.callFunction_24 to L.stringSuffix

def entry (f : Fn) : Int64 := if f.dollar then textpc%L.stringSuffix else textpc%L.functionOpen

theorem enter (h : Top w env shadow r loc lines last dst st n (f.token :: xs) textpc%L.callFunction s m)
    (gas : Nat) :
    ∃ c : Context st dst f, ∃ g t u, gas ≤ g ∧
      Top w env shadow r loc lines last dst c.stack n (spaces xs) (entry f) t u ∧
      Console.cycle .terminal (gas+8+skipCost xs+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have dep := h.depth
  let c : Context st dst f := ⟨st.sp-80,s.get .X2,s.get .X28,s.get .X30,by omega,
    h.stack.native.upper,fun i v mem => (h.stack.native.saved i v mem).1,
    h.machine.rep.safe.link,h.machine.rep.safe.lr,h.link,h.saved.reg⟩
  have offset := c.offset
  have lo : 196608 ≤ c.p := by omega
  have sp : Space m.data (c.p+80) := by rw [offset];exact Space.live h
  have fn : s.get .X1 = CPU.widen f.byte := by rw [←f.head_eq xs];exact h.cursor.head
  obtain ⟨b,hb,sb,kb,saved,x⟩ := c.save h.machine sp lo rfl h.stack.top rfl rfl fn (gas+8+skipCost xs+1)
  let a := s.put .X3 (s.get .X1)
  have fa : Frame s a [.X3] := Frame.refl.put (by decide)
  obtain ⟨d,hd,kd,y⟩ := hb.step (textstep%L.callFunction_16 s) (gas+8+skipCost xs)
  have cur : Cursor last (f.byte::packed xs) a := by
    have old := keep h.cursor fa
    cases f <;> exact old
  obtain ⟨t,u,ft,last',look,ku,z⟩ := hd.next h.input.toTail.toTokens.tail cur
    (dst := textpc%L.callFunction_24) (textstep%L.callFunction_20 a) (gas+8)
  have ft' : Frame s t (.X3::nextRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨input,used⟩ := token h.input
  have high := kd.trans ku
  have active := Calls.enter h ft' last' (sb.keep high) (kb.trans (.upper high)) (by omega) (by omega)
    (saved.keep lo high) f.reserve input used look
  have code : t.get .X3 = CPU.widen f.byte := by rw [ft.reg _ (by decide)];simp [get_put,fn]
  obtain ⟨q,fq,path⟩ := Path.test checks t
  have route : Test.select textpc%L.stringSuffix (CPU.widen f.byte) suffix = entry f := by cases f <;> rfl
  rw [code,route] at path
  obtain ⟨g,v,le,hv,kv,final⟩ := last'.walk path gas
  have res := active.move fq hv kv
  have ready : Top w env shadow r loc lines last dst c.stack n (spaces xs) (entry f) q v :=
    {res with
      stack := ⟨res.stack.bytes,res.stack.top,res.stack.floor,res.stack.saved,res.stack.native⟩
      saved := res.saved.free (fun _ _ _ _ => rfl) (.same rfl)}
  exact ⟨c,g,q,v,le,ready,x.trans (y.trans (z.trans final))⟩

end Builtin

end GWBasic.Proofs.Text.Expression
