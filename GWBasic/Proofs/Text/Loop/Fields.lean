import GWBasic.Proofs.Text.Loop.Write
import GWBasic.Proofs.Interactive.Loop.Fields

/-! The frame's tag, width and direction are set before storing the stride. -/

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
open Entry.Flow.Loop (storeRegs narrowBytes)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended (region)
variable {start bound stride : Value}


open Entry.Flow.Loop (fieldsRegs)
open Entry.Flow.Loop renaming Block → Fields

theorem fields (h : Active w env shadow loc lines textpc%L.saveStride_4 s m)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length)) (space : env.stack.length < Spec.frameLimit)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride) (typed : stride.kind = kind)
    (gas : Nat) :
    ∃ t u, Fields s t (base env.stack.length) i kind stride ∧
      Kept env.stack.length s t ∧ Active w env shadow loc lines textpc%L.saveStride_48 t u ∧
      Console.cycle .terminal (gas+11) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have fit := room space
  obtain ⟨b,a,t,path,wb,wa,wt⟩ := Entry.Flow.Loop.Extended.fields ptr fit dest val typed 0
  obtain ⟨u,rep,upper,eq⟩ := Block.silent h.here.rep path gas
  have f : Fields s t (base env.stack.length) i kind stride := ⟨b,a,wb,wa,wt⟩
  have mem := ((Kept.write wb h.frames.fits (.inl ⟨Nat.le_refl _,by simp;omega⟩)).trans
    (Kept.write wa h.frames.fits (.inl ⟨by omega,by simp;omega⟩))).trans
    (Kept.write wt h.frames.fits (.inl ⟨by omega,by simp;omega⟩))
  have keep : bytesAt t 877 [count env.stack.length] := by
    apply wt.preserve (by simp;omega) _ (by simp) (.inr (by simp;omega))
    apply wa.preserve (by simp;omega) _ (by simp) (.inr (by simp;omega))
    exact wb.preserve (by simp;omega) h.frames.size (by simp) (.inr (by simp;omega))
  exact ⟨t,u,f,mem,⟨mem.live (env:=env) h.toLive (f.reg _ (by decide)) (f.reg _ (by decide)) rep upper,
    h.origin.keep (f.reg _ (by decide)) (f.reg _ (by decide)) (f.reg _ (by decide)),
    (f.reg _ (by decide)).trans h.column,h.frames.fits,keep,h.frames.cells.keep mem.frames⟩,eq⟩

open Entry.Flow.Loop.Extended hiding Cursor exec more in
theorem saveFields (h : Active w env shadow loc lines textpc%L.saveStride_4 s m)
    (src : SourceAt w shadow r s loc lines stop) (rest : Rest r xs ys)
    (cur : Cursor stop (packed xs) s) (narrow : kind ≠ .double)
    (first : At s 880 start) (lim : At s (base env.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : stride.kind = kind)
    (ptr : s.get .X8 = .ofNat 64 (base env.stack.length))
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride)
    (space : env.stack.length < Spec.frameLimit)
    (pending : Spec.Pending) (enough : 6400128 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending)
      ⟨loc,ys,lines⟩ ⟨name i kind,start,bound,stride⟩ Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  have fit := room space
  obtain ⟨j,rfl⟩ := splitGas gas 11
  obtain ⟨a,b,block,mem,atA,eq⟩ := fields h ptr space dest val z j
  have site := preserveSource mem src atA.origin (fun _ => block.reg _ (by decide))
  have look := preserveCursor mem h src rest.suffix cur (block.reg _ (by decide)) (block.reg _ (by decide))
  have short := narrowBytes narrow
  have pos : a.get .X8+16 = .ofNat 64 (base env.stack.length+16) := by
    rw [block.reg _ (by decide),ptr,BitVec.ofNat_add];rfl
  obtain ⟨k,rfl⟩ := splitGas j 82
  obtain ⟨g,t,u,low,wr,last,_,run⟩ := writeAt atA (block.held val) pos
    (.inl ⟨by omega,by rw [z];omega⟩) (dst:=textpc%L.saveStride_56)
    (textstep%L.saveStride_48 _) (textstep%L.saveStride_52 _) k
  obtain ⟨next,ct⟩ := lowWrite (env:=env) atA.toLive site rest.suffix look wr (by rw [span,z];omega)
  rw [eq,run]
  exact push last next rest ct (block.data fit wr narrow first lim x y z)
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans ptr))
    ((wr.reg _ (by decide)).trans ((block.reg _ (by decide)).trans dest)) space pending (by omega)


open Entry.Flow.Loop.Extended hiding Cursor exec more in
theorem saveStride (h : Active w env shadow loc lines textpc%L.saveStride s m)
    (src : SourceAt w shadow r s loc lines stop) (rest : Rest r xs ys)
    (cur : Cursor stop (packed xs) s) (narrow : kind ≠ .double)
    (first : At s 880 start) (lim : At s (base env.stack.length+8) bound)
    (x : start.kind = kind) (y : bound.kind = kind) (z : stride.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s stride)
    (space : env.stack.length < Spec.frameLimit)
    (pending : Spec.Pending) (enough : 6400136 ≤ gas) :
    Matches (Related P) (lift env (Spec.enterLoop .terminal (env.state w pending)
      ⟨loc,ys,lines⟩ ⟨name i kind,start,bound,stride⟩ Spec.Session.invalidCounter))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  obtain ⟨g,t,u,left,fr,last,ptr,_,eq⟩ := Control.Stack.available h
    (dst:=textpc%L.saveStride_4) (textstep%L.saveStride _) j
  rw [ite_eq_right (Nat.not_le.mpr space)] at last
  rw [eq]
  exact saveFields last (src.keep fr) rest (keep cur fr) narrow (first.same fr.mem) (lim.same fr.mem)
    x y z (ptr space) ((fr.reg _ (by decide)).trans dest) (val.frame fr) space pending (by omega)

end GWBasic.Proofs.Text.Loop
