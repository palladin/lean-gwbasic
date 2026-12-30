import GWBasic.Proofs.Text.Loop.Decision

/-! Run one packed record. The scan budget charges each byte once, including the payload of each numeric token. -/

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


inductive RowResult (r : Fragment) (stop max : Nat) (s : CPU.State) : Sum Nat Code → Int64 → Prop
  | endOfLine {d : Nat} (cur : Cursor stop [] s) (val : s.get .X6 = .ofNat 64 d) (small : d ≤ max) :
      RowResult r stop max s (.inl d) textpc%L.scanLoopLine
  | found {ys : Code} (cur : Cursor stop (packed ys) s) (input : Input r ys) :
      RowResult r stop max s (.inr (unpack ys)) textpc%L.matchingNext_4

theorem scan {bound : Nat} (a : Tokens xs) (suf : List.IsSuffix xs r.encoded.body)
    (src : InList list xs) (cur : Cursor stop (packed xs) s)
    (val : s.get .X6 = .ofNat 64 depth) (state : s.get .X5 = flag list)
    (small : depth + size xs ≤ bound) (limit : bound ≤ 65536) :
    ∃ dst t, Path (2+40*size xs) textpc%L.findNext s dst t ∧
      Frame s t changes ∧ RowResult r stop bound t (scanNext.loop depth list (unpack xs)) dst := by
  induction xs generalizing s depth list with
  | nil =>
    have step := steps% L.findNext .. L.findNext_4 from s
    rw [ite_eq_left (by rw [compared_eq,beq_iff_eq];exact cur.head)] at step
    have fr : Frame s (compared s .X1 0) [] := Frame.refl.cmp
    have empty : scanNext.loop depth list (unpack []) = .inl depth := by cases depth <;> rfl
    rw [empty]
    exact ⟨_,_,step,fr.weaken (by decide),.endOfLine (cur.keep fr) val (by omega)⟩
  | cons x xs ih =>
    rw [Entry.Flow.size_cons] at small ⊢
    obtain ⟨d,t,path,fr,regs,next,len⟩ := decision a suf src cur val (by omega) state
    have look := keep cur fr
    have width := (tag_ok a.ok).2.1
    have pos : 0 < (tokenBytes x).length := by omega
    cases d with
    | hit =>
      obtain ⟨eq,align⟩ := next
      have one := len rfl
      obtain ⟨b,bs,bytes⟩ := List.exists_cons_of_ne_nil (show tokenBytes x ≠ [] from List.ne_nil_of_length_pos pos)
      rw [bytes,List.length_cons] at one
      have nil : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst bs
      rw [packed,List.flatMap_cons,bytes,List.singleton_append] at look
      obtain ⟨v,run,fv,after⟩ := callNext look (dst:=textpc%L.matchingNext_4) (textstep%L.matchingNext _)
      rw [a.tail.bytes] at after
      rw [eq]
      have lead : Entry.leading (packed xs) ≤ size xs := Entry.leading_le _
      exact ⟨_,_,(path.add run).extend (by change 26+(7+Entry.leading (packed xs)*5) ≤ _;omega),
        (fr.weaken (by decide)).trans (fv.weaken (by decide)),.found after (afterClose suf a align)⟩
    | follow n l =>
      obtain ⟨eq,track,le⟩ := next
      obtain ⟨v,step,fv,after⟩ := Control.Stack.skipToken a.ok look textpc%L.findNext
      have advance := (Path.step (textstep%L.scanLoop t)).add step
      obtain ⟨dst,z,run,fz,result⟩ := ih a.tail ((List.suffix_cons _ _).trans suf) track after
        ((fv.reg _ (by decide)).trans regs.1) ((fv.reg _ (by decide)).trans regs.2) (by omega)
      rw [eq]
      exact ⟨dst,z,((path.add advance).add run).extend (by omega),
        ((fr.weaken (by decide)).trans (fv.weaken (by decide))).trans fz,result⟩

end GWBasic.Proofs.Text.Loop
