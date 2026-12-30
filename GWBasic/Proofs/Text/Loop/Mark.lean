import GWBasic.Proofs.Text.Loop.CheckExit

/-! Store the address of the matching NEXT without changing the saved bounds or any enclosing call or loop. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}
open Entry.Flow.Loop (slotEq mismatch)
open Entry.Flow.Assignment (name)
open Defaults (alpha)
open Spec.Session (invalidCounter)


theorem lowWrite {j : Nat} {bs : List UInt8}
    (live : Live w env shadow pc s m) (src : SourceAt w shadow r s loc lines stop)
    (suf : List.IsSuffix xs r.encoded.body) (cur : Cursor stop (packed xs) s)
    (wr : Writes s t j bs rs) (hi : j+bs.length ≤ 912)
    (recAddr : XReg.X10 ∉ rs := by decide) (mode : XReg.X24 ∉ rs := by decide)
    (number : XReg.X12 ∉ rs := by decide) (ptr : XReg.X4 ∉ rs := by decide)
    (look : XReg.X1 ∉ rs := by decide) :
    SourceAt w shadow r t loc lines stop ∧ Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := siteOf src
  have lo := (Control.Stack.buffer (env:=env) live site suf).1
  refine ⟨?_,cur.fits,cur.size,wr.preserve (by omega) cur.data ?_ (.inr (by omega)),
    (wr.reg _ ptr).trans cur.ptr,(wr.reg _ look).trans cur.head⟩
  · cases src with
    | direct buf =>
      have := Statement.code_bound r.origin
      exact .direct (wr.preserve (by omega) buf (by simp;omega) (.inr (by omega)))
    | stored pos b m n =>
      exact .stored pos ((wr.reg _ recAddr).trans b) ((wr.reg _ mode).trans m) ((wr.reg _ number).trans n)
  have := cur.fits
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

theorem markExit (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.matchingNext_4 s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : cost env.stack + 87020 ≤ gas) :
    Matches (Related P) (checkExit env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) := by
  let j := base env.stack.length
  have fit : j + 24 ≤ 496 := room a.room
  have small : stop - (packed xs).length < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) cur.fits
  obtain ⟨t,run,wr⟩ := Entry.Flow.Loop.Extended.mark a.ptr fit cur.ptr small 0
  change Writes s t (j+12) (word (positionOf stop xs)) markRegs at wr
  have len : (word (positionOf stop xs)).length = 2 := rfl
  have k := Control.Stack.Kept.write wr h.frames.fits (.inl ⟨Nat.le_add_right _ _,by omega⟩)
  obtain ⟨next,look⟩ := lowWrite (env:=env) h.toLive src input.suffix cur wr (by omega)
  obtain ⟨g,rfl⟩ := splitGas gas 8
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep run g
  have live := k.live (env:=env) h.toLive (wr.reg _ (by decide)) (wr.reg _ (by decide)) rep upper
  have last : Searching w env shadow loc lines textpc%L.matchingNext_36 t u :=
    ⟨live,h.origin.keep (wr.reg _ (by decide)) (wr.reg _ (by decide)) (wr.reg _ (by decide)),
      (wr.reg _ (by decide)).trans h.column,h.frames.fits,
      wr.preserve (by omega) h.frames.size (by simp) (.inr (by omega)),h.frames.cells.keep k.frames⟩
  obtain ⟨q,zs,endPos,row,ok,rest,site,mem⟩ := a.saved
  have saved : Frames.Saved w shadow p t j :=
    ⟨q,zs,endPos,row,ok,rest,Frames.Keep.site k.frames site,wr.preserve (by omega) mem
      (by change j+2+6 ≤ 65536;omega) (.inl (by change j+2+6 ≤ j+12;omega))⟩
  have data := a.data.transfer (t:=t) (fun mem pos => wr.preserve (by omega) mem (by omega) (by omega))
  rw [eq]
  exact validate ⟨a.room,(wr.reg _ (by decide)).trans a.ptr,(wr.reg _ (by decide)).trans a.dest,data,saved⟩
    last next input (wr.bytes (by omega)) look pending (by omega)

end GWBasic.Proofs.Text.Loop
