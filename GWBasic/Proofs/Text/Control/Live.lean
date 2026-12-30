import GWBasic.Proofs.Text.Control.Lookup
import GWBasic.Proofs.Text.Saved
import GWBasic.Proofs.Text.Statement.Direct

/-! The program and variables during statement execution. The CPU
always has a concrete program end once a command has been submitted. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located transfer Context)
open Kraken.AArch64 (MachineState XReg)

structure Live (w : Spec.Workspace) (env : Spec.Environment) (packed : Spec.Workspace)
    (pc : Int64) (s : CPU.State) (m : MachineState) (sp : Nat := 262144) : Prop where
  saved : Saved w env packed s m
  stored : Stored packed s
  limit : s.get .X11 = .ofNat 64 (start packed.lines)
  here : Reader.Result s m pc s m sp

variable {w packed : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {rs : List XReg} {n sp : Nat}

theorem Live.direct {env : Runtime} (saved : Saved w env packed s m) (ctx : Statement.Work w env packed s)
    (here : Reader.Result s m pc s m) : Live w env packed pc s m := by
  refine ⟨saved,ctx.stored,?_,here⟩
  rw [ctx.limit, ← program_size]

theorem Live.move (a : Live w env packed pc s m sp) (fr : Frame s t rs)
    (rep : Block.Represents (located pc' t) u) (kept : CPU.PreservesUpper m.data u.data)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide) :
    Live w env packed pc' t u sp := by
  have reached := a.here.advance rep kept (fun _ _ _ _ => by rw [CPU.State.read,fr.mem];rfl)
  have limit := (fr.reg _ last).trans a.limit
  exact ⟨a.saved.unchanged reached.memory,
    transfer a.stored fr.mem (fr.reg _ curr) (by rw [←program_size];exact limit),
    limit,⟨rep,reached.base,reached.stack,reached.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩

theorem Live.suffix {pre post} (a : Live w env packed pc s m sp) (p : Position w packed pre post) :
    s.get .X11 = .ofNat 64 (address pre + (records (post.map Row.encoded)).length) ∧
    address pre + (records (post.map Row.encoded)).length ≤ 61324 ∧
    bytesAt s (address pre) (records (post.map Row.encoded)) := by
  have whole : records packed.lines =
      records (pre.map Row.encoded) ++ records (post.map Row.encoded) := by
    rw [p.split]; exact List.flatMap_append
  have size := a.stored.capacity
  rw [← program_size] at size
  change (records packed.lines).length ≤ 60300 at size
  rw [whole,List.length_append] at size
  have mem := a.stored.listing
  change bytesAt s 1024 (records packed.lines) at mem
  rw [whole,bytesAt.append] at mem
  refine ⟨?_,by unfold address start; omega,mem.2⟩
  rw [a.limit,start,whole,List.length_append,address,start,Nat.add_assoc]

structure RecordAt (pre : List Row) (r : Row) (s : CPU.State) : Prop where
  small : r.number ≤ 65529
  ok : CodeOK r.encoded.body
  short : (r.encoded.body.flatMap tokenBytes).length ≤ 2295
  fits : address pre + (record r.encoded).length ≤ 61324
  bytes : bytesAt s (address pre) (record r.encoded)

theorem Live.recordAt {pre r post} (a : Live w env packed pc s m sp) (p : Position w packed pre (r::post)) :
    RecordAt pre r s := by
  have mem : r.encoded ∈ packed.lines := by rw [p.split]; simp
  have valid := a.saved.table.valid
  obtain ⟨_,fits,buf⟩ := a.suffix p
  have split : records ((r::post).map Row.encoded) =
      record r.encoded ++ records (post.map Row.encoded) := rfl
  rw [split,List.length_append] at fits
  exact ⟨valid.number _ mem,valid.source _ mem,valid.size _ mem,by omega,(bytesAt.append.mp buf).1⟩

end GWBasic.Proofs.Text.Control
