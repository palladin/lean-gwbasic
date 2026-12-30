import GWBasic.Proofs.Text.Frames.Token
import GWBasic.Proofs.Interactive.Control.FrameRead

/-! A saved continuation recovers its original direct or stored position and reads the delimiter at that exact address. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Interactive.Entry.Flow.Stack.Extended
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}

/-- A failed FOR search restores its cursor before the reserved slot has
a valid exit address. No part of the restore routine reads that address. -/
theorem restoreLocation (live : Live w env shadow pc s m)
    (column : s.get .X13 = .ofNat 64 env.column) (site : Frames.Site w shadow r s loc lines stop row)
    (suffix : List.IsSuffix xs r.encoded.body)
    (mem : bytesAt s (i+2) (savedBytes (positionOf stop xs) row (loc.getD 0)))
    (ptr : s.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.restoreFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ t.mem = s.mem ∧
      SourceAt w shadow r t loc lines stop ∧
      Live w env shadow dst t u ∧ Origin w shadow t loc lines ∧
      t.get .X13 = .ofNat 64 env.column ∧ Cursor stop (packed xs) t ∧
      t.get .X8 = .ofNat 64 i ∧
      Console.cycle .terminal (gas+30) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨sr,sl,zero,_⟩ := siteBounds (env:=env) live site
  obtain ⟨lo,hi,buf⟩ := buffer (env:=env) live site suffix
  have fitPos : positionOf stop xs < 65536 := by unfold positionOf;omega
  let a := s.put .X30 dst.toUInt64.toBitVec
  have call : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨b,step,first,high⟩ := Block.single live.here.rep ordinary bl
  obtain ⟨x,one,fx,pos,recAddr,num⟩ := readFrame ((call.reg _ (by decide)).trans ptr)
    fit fitPos sr sl (mem.same call.mem) (gas+8)
  obtain ⟨k,y,left,two,fy,kind⟩ := restoreMode recAddr sr zero (gas+3)
  have tail := fx.trans (fy.weaken (by decide))
  have cut : region.cut textpc%L.readToken = true := by decide +kernel
  obtain ⟨c,rep,kept,_,eq⟩ := Block.reaches first (one.trans (two.trans (Block.exit cut k y)))
  have read := (live.move call first high).move tail rep kept
  have link : CPU.returnPC y .X30 = dst := by
    rw [tail.ret];unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  obtain ⟨g,rfl⟩ := splitGas k 3
  obtain ⟨t,u,ft,last',cur,run⟩ := fetch (env:=env) read (by omega) (by omega)
    (buf.same (tail.mem.trans call.mem)) ((fy.reg _ (by decide)).trans pos) link g
  have same := (ft.mem.trans tail.mem).trans call.mem
  obtain ⟨origin,src⟩ := current site same ((ft.reg _ (by decide)).trans ((fy.reg _ (by decide)).trans recAddr))
    ((ft.reg _ (by decide)).trans ((fy.reg _ (by decide)).trans num)) ((ft.reg _ (by decide)).trans kind)
  exact ⟨g,t,u,by omega,same,src,last',origin,
    (ft.reg _ (by decide)).trans ((tail.reg _ (by decide)).trans ((call.reg _ (by decide)).trans column)),
    cur,(ft.reg _ (by decide)).trans ((tail.reg _ (by decide)).trans
      ((call.reg _ (by decide)).trans ptr)),(Statement.internal_cycle step _).trans (eq.trans run)⟩

theorem restoreAt (live : Live w env shadow pc s m) (frames : Frames.Represents w shadow env.stack s)
    (column : s.get .X13 = .ofNat 64 env.column) (site : Frames.Site w shadow r s loc lines stop row)
    (suffix : List.IsSuffix xs r.encoded.body)
    (mem : bytesAt s (i+2) (savedBytes (positionOf stop xs) row (loc.getD 0)))
    (ptr : s.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.restoreFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ t.mem = s.mem ∧
      SourceAt w shadow r t loc lines stop ∧
      Active w env shadow loc lines dst t u ∧ Cursor stop (packed xs) t ∧
      t.get .X8 = .ofNat 64 i ∧
      Console.cycle .terminal (gas+30) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨g,t,u,left,same,src,last',origin,col,cur,base,eq⟩ :=
    restoreLocation (env:=env) live column site suffix mem ptr fit bl gas ordinary
  exact ⟨g,t,u,left,same,src,⟨last',origin,col,frames.same same⟩,cur,base,eq⟩

theorem restore (live : Live w env shadow pc s m) (frames : Frames.Represents w shadow env.stack s)
    (column : s.get .X13 = .ofNat 64 env.column) (saved : Frames.Saved w shadow p s i)
    (ptr : s.get .X8 = .ofNat 64 i) (fit : i+7 < 65536)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.restoreFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ g r xs last t u, gas ≤ g ∧ CodeOK r.encoded.body ∧ Rest r xs p.body ∧
      SourceAt w shadow r t p.line p.following last ∧
      Active w env shadow p.line p.following dst t u ∧ Cursor last (packed xs) t ∧
      t.get .X8 = .ofNat 64 i ∧
      Console.cycle .terminal (gas+30) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨r,xs,last,row,ok,rest,site,mem⟩ := saved
  obtain ⟨g,t,u,left,_,src,h,cur,base,eq⟩ :=
    restoreAt live frames column site rest.suffix mem ptr fit bl gas ordinary
  exact ⟨g,r,xs,last,t,u,left,ok,rest,src,h,cur,base,eq⟩

end GWBasic.Proofs.Text.Control.Stack
