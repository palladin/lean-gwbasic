import GWBasic.Proofs.Text.Control.Transfer

/-! Stored EOL, REM, apostrophe and skipped ELSE all advance to the
next record, even when the discarded suffix contains binary literals. -/

namespace GWBasic.Proofs.Text.Control

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended
open Interactive.Entry (Frame located get_put compared compared_eq splitGas)
open Kraken.AArch64 (MachineState XReg)

verify_text L.skipOther_8 .. L.skipOther_8

variable {w shadow : Spec.Workspace} {env : Runtime} {pre post : List Row}
  {r : Row} {gas : Nat} {s : CPU.State} {m : MachineState} {P : Invariant} {xs : Spec.Code}

theorem next_record (pre : List Row) (r : Row) : address (pre ++ [r]) = stop pre r + 1 := by
  simp only [stop,address,start,records,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,record,
    List.length_cons,List.length_nil,body]
  have width : (littleEndian r.encoded.number 2).length = 2 := by simp [littleEndian]
  omega

theorem end_line (live : Live w env shadow textpc%L.endLine s m)
    (position : Position w shadow pre (r::post)) (mode : s.get .X24 = 1) (column : s.get .X13 = .ofNat 64 env.column)
    (frames : Frames.Represents w shadow env.stack s) (ok : CodeOK xs) (cur : Statement.Cursor (stop pre r) (xs.flatMap tokenBytes) s)
    (pending : Spec.Pending) (budget : 13801 + 11 * (xs.flatMap tokenBytes).length ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.beginLine .terminal (env.state w pending) (post.map Row.source)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let a := compared s .X24 0
  have prelude : exec (k+2) textpc%L.endLine s = exec k textpc%L.skipTail a := by
    rw [more (textstep%Statement.L.endLine s),more (textstep%Statement.L.endLine_4 _),
      compared_eq,mode,ite_eq_right (by decide)]
  have last : stop pre r - (xs.flatMap tokenBytes).length + (xs.flatMap tokenBytes).length =
      stop pre r := Nat.sub_add_cancel cur.size
  obtain ⟨g,t,ge,path,regs,whereAt⟩ := skipTail.run (s := a) ok k 13788
    (by omega) (by rw [last];exact cur.fits) cur.ptr (cur.data.same rfl)
  obtain ⟨j,rfl⟩ := splitGas g 1
  let v := t.put .X10 (t.get .X4)
  have move : exec (j+1) textpc%L.skipOther_8 t = exec j textpc%L.beginLine v :=
    more (textstep%L.skipOther_8 t)
  have go : exec (k+2) textpc%L.endLine s = Block.stop j (located textpc%L.beginLine v) :=
    prelude.trans (path.trans (move.trans (Block.exit (region := region) (pc := textpc%L.beginLine)
      (by decide +kernel) j v)))
  obtain ⟨u,actual,upper,_,same⟩ := Block.reaches live.here.rep go
  have frame : Frame s v [.X4,.X1,.X27,.X10] :=
    (Frame.refl.cmp.trans (regs.weaken (by decide))).put (by decide)
  have addr : v.get .X10 = .ofNat 64 (address (pre ++ [r])) := by
    rw [next_record,← last]
    unfold v
    rw [get_put,ite_eq_left rfl,whereAt]
  rw [same]
  exact beginLine (live.move frame actual upper) position.shift addr ((frame.reg _ (by decide)).trans column)
    (frames.same frame.mem) (by rw [frame.reg _ (by decide),mode]; decide) pending (by omega)

theorem endLine_correct (cmd : Running w env shadow)
    (h : Statement.handler (Statement.body cmd.row) = .endLine) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.live
  rw [h] at here
  have cur := cmd.cursor
  rw [Statement.physical cmd.ok] at cur
  have ok : CodeOK (Statement.normalized cmd.row) := cmd.ok.sub (List.dropWhile_subset _)
  rw [Running.spec,Running.positionAt,Statement.end_spec cmd.ok h,Running.run]
  apply end_line here cmd.position cmd.mode cmd.column cmd.frames ok cur
  have := cur.size
  have := cur.fits
  have b := cmd.enough
  unfold Statement.reserve at b
  omega

end GWBasic.Proofs.Text.Control
