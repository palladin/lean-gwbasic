import GWBasic.Proofs.Text.Loop.FindNext

/-! A frame write leaves the active statement intact, even if the command lives in the direct input buffer. -/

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
open Control.Stack (Kept origin updateOrigin siteBounds)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow.Stack.Extended (pushSize saveCursor)
open Statement (Rest)
variable {v : Value} {j : Nat} {bs : List UInt8}


theorem preserveSource (k : Kept n s t) (src : SourceAt w shadow r s loc lines stop)
    (whereAt : Control.Origin w shadow t loc lines)
    (base : loc ≠ none → t.get .X10 = s.get .X10) :
    SourceAt w shadow r t loc lines stop := by
  cases src with
  | direct buf =>
    have := Statement.code_bound r.origin
    exact .direct (k.frames buf (.inr ⟨Nat.le_refl _,by simp;omega⟩))
  | stored pos b _ _ =>
    have mode := origin whereAt
    exact .stored pos ((base (by simp)).trans b) mode.1 (mode.2 _ rfl)

theorem preserveCursor (k : Kept n s t) (h : Active w env shadow loc lines pc s m)
    (src : SourceAt w shadow r s loc lines stop)
    (suf : List.IsSuffix xs r.encoded.body) (cur : Cursor stop (packed xs) s)
    (ptr : t.get .X4 = s.get .X4) (look : t.get .X1 = s.get .X1) :
    Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := siteOf src
  have lo := (Control.Stack.buffer (env:=env) h.toLive site suf).1
  have hi : stop < 63240 := by
    cases src with
    | direct buf => have := Statement.code_bound r.origin;unfold Fragment.stop;omega
    | stored pos _ _ _ =>
      have fit := (h.toLive.recordAt pos).fits
      rw [Entry.Store.Extended.record_length] at fit
      unfold Control.stop;omega
  refine ⟨cur.fits,cur.size,k.work cur.data (.inr (.inr ⟨lo,?_⟩)),
    ptr.trans cur.ptr,look.trans cur.head⟩
  have := cur.size
  rw [List.length_append,List.length_singleton]
  omega

verify_text L.saveStride_56 .. L.saveStride_68

theorem searchStart (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow p.line p.following textpc%L.saveStride_60 s m)
    (src : SourceAt w shadow r s p.line p.following stop)
    (rest : Rest r xs p.body) (cur : Cursor stop (packed xs) s)
    (pending : Spec.Pending) (enough : 6400003 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending) p hdr Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  have path := steps% L.saveStride_60 .. L.saveStride_68 from s
  have fr : Frame s ((s.put .X6 0).put .X5 0) [.X6,.X5] := by keep_registers
  obtain ⟨k,le,run⟩ := path
  obtain ⟨g,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,eq⟩ := h.reach fr (run 0) g
  rw [eq]
  exact findNextCorrect (a.keep fr) last (src.keep fr) rest (keep cur fr)
    (by simp [get_put]) (by simp [get_put]) pending (by omega)

end GWBasic.Proofs.Text.Loop
