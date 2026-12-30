import GWBasic.Proofs.Text.Loop.Depth

/-! Every search transition consumes a token or lands at the counter of the matching NEXT. -/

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
open Control.Stack (Loose Plain alignedShape)
open Screen (Aligned)
open Spec (scanNext findNext)
open Entry.Flow (space_free)
variable {x : Token} {list : Bool} {depth : Nat}
open Entry.Flow.Loop.Search (stopList flag)
open Entry.Store.Extended (tag tag_ok)


def Decision.tracks (n : Nat) (xs : Code) (out : Sum Nat Code) : Decision → Prop
  | .hit => out = .inr (unpack (spaces xs)) ∧ Aligned xs
  | .follow d l => out = scanNext.loop d l (unpack xs) ∧ InList l xs ∧ d ≤ n+1

theorem tracks (suf : List.IsSuffix (x::xs) r.encoded.body)
    (state : InList list (x::xs)) (n : Nat) :
    (choose n (visit x list)).tracks n xs (scanned n xs (visit x list)) := by
  cases eq : visit x list with
  | nest => exact ⟨rfl,nofun,Nat.le_refl _⟩
  | skip l => exact ⟨rfl,skipList state eq,Nat.le_succ _⟩
  | close =>
    have aligned := (closeList suf state eq).1
    cases n with
    | zero => exact ⟨rfl,aligned⟩
    | succ k => exact ⟨rfl,fun _ => .start aligned,by omega⟩

abbrev changes : List XReg := [.X5,.X6,.X30,.X4,.X27,.X1]

theorem decision (a : Tokens (x::xs)) (suf : List.IsSuffix (x::xs) r.encoded.body)
    (src : InList list (x::xs)) (cur : Cursor stop (packed (x::xs)) s)
    (val : s.get .X6 = .ofNat 64 depth) (small : depth ≤ 65536) (state : s.get .X5 = flag list) :
    ∃ d : Decision, ∃ t, Path 26 textpc%L.findNext s d.target t ∧
      Frame s t [.X5,.X6] ∧ d.regs t ∧ d.tracks depth xs (scanNext.loop depth list (unpack (x::xs))) ∧
      (d = .hit → (tokenBytes x).length = 1) := by
  obtain ⟨b,fb,first⟩ := classify a cur state
  obtain ⟨t,second,ft,regs⟩ :=
    decideStep ((fb.reg _ (by decide)).trans val) small ((fb.reg _ (by decide)).trans state) x
  rw [scanWord _ _ a]
  refine ⟨_,t,first.add second,(fb.weaken (by decide)).trans ft,regs,tracks suf src _,?_⟩
  intro hit
  apply (closeList suf src _).2
  cases eq : visit x list <;> rw [eq] at hit <;> first | rfl | contradiction

theorem callNext {bs : List UInt8}
    (cur : Cursor stop (b::bs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Path (7+Entry.leading bs*5) pc s dst t ∧ Frame s t Control.Path.nextRegs ∧
      Cursor stop (Entry.afterSpaces bs) t := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,ft,next,run⟩ := Control.Path.nextChar (keep cur fr) 0
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at run
  exact ⟨t,((Path.step bl plain).add (.ofZero run)).extend (by omega),
    (fr.weaken (by decide)).trans (ft.weaken (by decide)),next⟩

end GWBasic.Proofs.Text.Loop
