import GWBasic.Proofs.Interactive.Input.Suffix

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Printing (chars literal consumed)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs ys : Code}

verify_pc L.inputCmd_12 .. L.inputCmd_36

private theorem quoted (fixLine : Correction) (h : Saved s p stop xs m)
    (cur : Cursor stop (.char '"' :: ys) m) (args : spaces xs = .char '"' :: ys)
    (src : Reach (.char '"' :: ys)) (lo : 1243000 ≤ gas) :
    Sim (response s p xs) (exec gas pc%L.inputCmd_32 m) := by
  obtain ⟨cs,z,tail,rfl,no,close,shape⟩ := literal src.shape.step
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let pos := m.get .X4+1
  let a := (m.put .X3 pos).put .X5 pos
  have fr : Frame m a [.X3,.X5] := by unfold a; keep_registers
  have ptr : pos = .ofNat 64 (address stop (chars cs ++ z)) := cur.toBuffer.nextPtr cur.ptr rfl
  have buf := cur.toBuffer.tail.keep fr.mem
  obtain ⟨g,t,left,run,ft,last⟩ := scan buf (by simp [a,get_put,ptr]) no close
    (by omega : 1224000+18400 ≤ k)
  execute_pc L.inputCmd_32 .. L.inputCmd_36
  rw [get_put,ite_eq_left rfl,run]
  have ctx := (h.keep fr).keep ft
  rcases close with ⟨rfl,rfl⟩ | rfl
  · rw [ite_eq_left rfl,response,unclosed p args no]
    exact fixLine ctx.status (by omega)
  rw [ite_eq_right (by simp)]
  have used := consumed (ys := .char '"' :: tail) no (.inr rfl)
  have tailSrc : Reach tail := ⟨shape,Nat.le_trans (weight_le used.suffix) src.bound⟩
  have rest : (splitArgs (spaces xs)).2 = (splitArgs (spaces tail)).2 := by
    rw [args,split_spaces tail]; exact used.rest.symm
  exact suffix fixLine ctx tailSrc (quotedSpec p args no) rest (buf.keep ft.mem)
    ((ft.reg _ (by decide)).trans (by simp [a,get_put,ptr])) last left

private theorem beginPrompt (fixLine : Correction) (h : Saved s p stop xs m)
    (cur : Cursor stop (spaces xs) m) (lo : 1244000 ≤ gas) :
    Sim (response s p xs) (exec gas pc%L.inputCmd_12 m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 5
  let a := compared (((m.put .X3 0).put .X5 0).put .X6 59) .X1 34
  have fr : Frame m a [.X3,.X5,.X6] := by unfold a; keep_registers
  have cmp : a.equal = true ↔ ∃ tail, spaces xs = .char '"' :: tail := by
    simp only [a,compared_eq,get_put,reduceCtorEq,ite_false,cur.val,beq_iff_eq]
    refine Iff.trans (Scan.byte_eq (b := head (spaces xs)) (v := 34)) ?_
    exact head_char (b := 34) cur.ok (by decide) (by decide)
  execute_pc L.inputCmd_12 .. L.inputCmd_28
  have src := h.src.tail.spaces
  by_cases quote : ∃ tail, spaces xs = .char '"' :: tail
  · rw [ite_eq_right (by simp; exact cmp.mpr quote)]
    obtain ⟨ys,eq⟩ := quote
    have next := cur.keep fr
    rw [eq] at src next
    exact quoted fixLine (h.keep fr) next eq src (by omega)
  rw [ite_eq_left (by simp; exact Bool.eq_false_iff.mpr (mt cmp.mp quote))]
  have prompt : Prompt a "? " := by
    refine ⟨0,[],true,.inl rfl,by decide,bytesAt.nil,?_,?_,?_,rfl⟩ <;>
      simp [a,get_compared,get_put]
  exact ask fixLine (h.keep fr) (cur.keep fr) src prompt (plain p quote) rfl (by omega)

/-- The initial command and a retry after an invalid answer enter the
same code with X4 at the saved INPUT keyword. -/
theorem enter (fixLine : Correction) (h : Status s p stop m)
    (cur : Cursor stop (.keyword .input :: xs) m) (src : Reach (.keyword .input :: xs))
    (lo : 1256000 ≤ gas) : Sim (response s p xs) (exec gas pc%L.inputCmd m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 29
  obtain ⟨g,a,row,left,run,act,atCmd,origin,mem⟩ := save h cur k
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨u,t,spare,call,fr,args⟩ := following atCmd.toBuffer atCmd.ptr rfl
    pc%L.inputCmd_12 (by omega : 1244000+11500 ≤ j)
  have go : exec j pc%L.nextChar (a.put .X30 pc%L.inputCmd_12) = _ := call
  rw [run,more (step%L.inputCmd_8 _),go]
  have saved : Saved s p stop xs a := ⟨act,atCmd.toBuffer,src,row,origin,mem⟩
  exact beginPrompt fixLine (saved.keep fr) args spare

theorem correct (fixLine : Correction) : Handle (.keyword .input) := by
  intro s p stop gas m xs h start _ cur fuel
  rw [Spec.execute,parse_command start (by decide),Spec.Parser.command]
  exact enter fixLine h cur (h.tokens start) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Input
