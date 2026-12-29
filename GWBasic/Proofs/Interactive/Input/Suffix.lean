import GWBasic.Proofs.Interactive.Input.Parse

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Printing (chars)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs ys tail : Code}

verify_pc L.promptSuffix .. L.promptNext

variable {cs : List Char}

private def tests : List Test.Case := [⟨.eq,59,pc%L.promptNext⟩,⟨.ne,44,pc%L.syntax⟩]

private theorem chain : Test.Chain .X1 pc%L.promptNext pc%L.promptSuffix_12 tests := by
  test_chain L.promptSuffix_12 to L.promptNext

private theorem targetPC : ∀ b : UInt8, Test.select pc%L.promptNext (CPU.widen b) tests =
    if b = 59 ∨ b = 44 then pc%L.promptNext else pc%L.syntax := by decide +kernel

private def mark (q : Bool) : Char := if q then ';' else ','

private theorem marker (cur : Cursor stop xs m) (ok : head xs = 59 ∨ head xs = 44) :
    ∃ (q : Bool) (tail : Code), xs = .char (mark q) :: tail ∧ m.get .X1 = if q then 59 else 44 := by
  rcases ok with semi | comma
  · obtain ⟨tail,eq⟩ := (head_char (b := 59) cur.ok (by decide) (by decide)).mp semi
    exact ⟨true,tail,eq,by rw [cur.val,semi]; rfl⟩
  obtain ⟨tail,eq⟩ := (head_char (b := 44) cur.ok (by decide) (by decide)).mp comma
  exact ⟨false,tail,eq,by rw [cur.val,comma]; rfl⟩

private theorem atMarker (fixLine : Correction) (h : Saved s p stop xs m)
    (cur : Cursor stop ys m) (src : Reach ys)
    (parse : parsed p xs = suffixRequest p cs ys)
    (rest : (splitArgs (spaces xs)).2 = (splitArgs ys).2)
    (buf : Buffer stop (chars cs ++ tail) m)
    (first : m.get .X3 = .ofNat 64 (address stop (chars cs ++ tail)))
    (last : m.get .X5 = .ofNat 64 (address stop tail)) (lo : 1212000 ≤ gas) :
    Sim (response s p xs) (exec gas pc%L.promptSuffix_8 m) := by
  obtain ⟨k,rfl⟩ := splitGas gas 5
  let a := m.put .X6 (m.get .X1)
  have fr : Frame m a [.X6] := Frame.refl.put (by decide)
  obtain ⟨j,b,left,test,fb,next⟩ := (cur.keep fr).tests chain k
  rw [targetPC] at test
  have step : exec (k+4) pc%L.promptSuffix_12 a = _ := test
  rw [more (step%L.promptSuffix_8 _),step]
  have ctx := (h.keep fr).keep fb
  by_cases ok : head ys = 59 ∨ head ys = 44
  · rw [ite_eq_left ok]
    obtain ⟨q,z,rfl,code⟩ := marker cur ok
    have question : b.get .X6 = if q then 59 else 44 := by
      rw [fb.reg _ (by decide)]
      simp [a,get_put,code]
    have prompt := quotedPrompt (buf.keep (fb.mem.trans fr.mem))
      ((fb.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans first))
      ((fb.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans last)) q question
    obtain ⟨u,rfl⟩ := splitGas j 1
    obtain ⟨g,t,spare,call,ft,args⟩ := following next.toBuffer next.ptr rfl pc%L.inputTargets
      (by omega : 1200000+11500 ≤ u)
    have go : exec u pc%L.nextChar (b.put .X30 pc%L.inputTargets) = _ := call
    rw [more (step%L.promptNext _),go]
    obtain ⟨eq,after⟩ := suffixSpec p cs z q
    exact ask fixLine (ctx.keep ft) args (src.tail (by cases q <;> decide)).spaces
      (prompt.keep ft) (parse.trans eq) (rest.trans after) spare
  rw [ite_eq_right ok,response,parse,badSuffix p cs (ys := ys)
    (mt (head_char (b := 59) cur.ok (by decide) (by decide)).mpr (fun e => ok (.inl e)))
    (mt (head_char (b := 44) cur.ok (by decide) (by decide)).mpr (fun e => ok (.inr e)))]
  exact fixLine ctx.status (by omega)

theorem suffix (fixLine : Correction) (h : Saved s p stop xs m)
    (src : Reach tail) (parse : parsed p xs = suffixRequest p cs (spaces tail))
    (rest : (splitArgs (spaces xs)).2 = (splitArgs (spaces tail)).2)
    (buf : Buffer stop (chars cs ++ .char '"' :: tail) m)
    (first : m.get .X3 = .ofNat 64 (address stop (chars cs ++ .char '"' :: tail)))
    (last : m.get .X5 = .ofNat 64 (address stop (.char '"' :: tail))) (lo : 1224000 ≤ gas) :
    Sim (response s p xs) (exec gas pc%L.promptSuffix m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 2
  let a := m.put .X4 (m.get .X5)
  have fr : Frame m a [.X4] := Frame.refl.put (by decide)
  have endBuf := buf.suffix (List.suffix_append (chars cs) (.char '"' :: tail))
  obtain ⟨g,t,left,call,ft,cur⟩ := following (endBuf.keep fr.mem) (by simp [a,get_put,last]) rfl
    pc%L.promptSuffix_8 (by omega : 1212000+11500 ≤ j)
  have go : exec j pc%L.nextChar (a.put .X30 pc%L.promptSuffix_8) = _ := call
  execute_pc L.promptSuffix .. L.promptSuffix_4
  rw [go]
  exact atMarker fixLine ((h.keep fr).keep ft) cur src.spaces parse rest
    (buf.keep (ft.mem.trans fr.mem))
    ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans first))
    ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans last)) left

end GWBasic.Proofs.Interactive.Entry.Flow.Input
