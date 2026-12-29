import GWBasic.Proofs.Interactive.Control.SubSuffix
import GWBasic.Proofs.Interactive.Control.PushSub
import GWBasic.Proofs.Interactive.Control.Alternative

namespace GWBasic.Proofs.Interactive.Entry.Flow.Subroutine

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Spec.Parser (skipSeparators)
open Reader (digit)
open Spec.Parser (returnPoint)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat} {xs ys : Code}

verify_pc L.saveSub
verify_pc L.goSub .. L.goSub_20

private def tests : List Test.Case := [⟨.lt,48,pc%L.syntax⟩,⟨.ge,58,pc%L.syntax⟩]

private theorem argument : Test.Chain .X1 pc%L.goSub_20 pc%L.goSub_4 tests := by
  test_chain L.goSub_4 to L.goSub_20

private theorem targetPC : ∀ b : UInt8, Test.select pc%L.goSub_20 (CPU.widen b) tests =
    if digit b then pc%L.goSub_20 else pc%L.syntax := by decide +kernel

/-- After the destination and the saved cursor have been found, the
call either reports a full stack or pushes a frame and uses GOTO. -/
private theorem save (h : Status s p stop m) (cur : Cursor stop xs m)
    (edge : Boundary xs ys) (src : Reach ys)
    (small : n ≤ 65529) (val : m.get .X17 = .ofNat 64 n) (lo : 677150 ≤ gas) :
    Sim (if s.stack.length ≥ Spec.frameLimit then Spec.report .terminal s p.line .memory else
      Spec.jump .terminal {s with stack := .sub {p with body := ys} :: s.stack} {p with body := ys} n)
      (exec gas pc%L.saveSub m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 8
  let a := m.put .X30 pc%L.saveSub_4
  have fr : Frame m a [.X30] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,ft,ptr⟩ := Stack.available (h.keep fr).active.frames j
  rw [more (step%L.saveSub _),run]
  have ctx := (h.keep fr).keep ft
  by_cases full : s.stack.length ≥ Spec.frameLimit
  · rw [ite_eq_left full,ite_eq_left full]
    exact report (d := .memory) ctx.active (.inl (by decide)) (by omega)
  rw [ite_eq_right full,ite_eq_right full,show CPU.returnPC a .X30 = pc%L.saveSub_4 by
    unfold a CPU.returnPC; rw [get_put,ite_eq_left rfl]; rfl]
  obtain ⟨k,rfl⟩ := splitGas g 36
  have room := Nat.lt_of_not_ge full
  obtain ⟨g,u,spare,push,act,target⟩ :=
    Stack.pushSub ctx ((cur.keep fr).keep ft) edge src (ptr room) room k
  rw [push]
  exact jump (p := {p with body := ys}) act.active act.place small
    (target.trans ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans val))) (by omega)

private theorem parse (start : skipSeparators p.body = .keyword .goSub :: xs) :
    Spec.parseStatement p.body =
      .ok (.goSub (splitArgs (spaces xs)).1,returnPoint false false (spaces xs)) := by
  rw [Spec.parseStatement,start,split_spaces,return_spaces]
  rfl

theorem correct (fixLine : Correction) : Handle (.keyword .goSub) := by
  intro s p stop gas m xs h start _ cur fuel
  rw [Spec.execute,parse start]
  change Sim (Spec.goSub .terminal s {p with body := returnPoint false false (spaces xs)}
    (splitArgs (spaces xs)).1) (exec gas pc%L.goSub m)
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨g,t,left,step,fr,args⟩ := Conditional.afterKeyword cur pc%L.goSub_4
    (by omega : 2246000 + 11500 ≤ j)
  have enter : exec j pc%L.nextChar (m.put .X30 pc%L.goSub_4) = _ := step
  obtain ⟨k,rfl⟩ := splitGas g 4
  obtain ⟨u,a,lo,check,fa,atArgs⟩ := args.tests argument k
  rw [targetPC] at check
  have go : exec (k+4) pc%L.goSub_4 t = _ := check
  rw [more (step%L.goSub _),enter,go,Spec.goSub]
  have ctx := (h.keep fr).keep fa
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d]
    obtain ⟨v,rfl⟩ := splitGas u 1
    obtain ⟨g,b,y,n,spare,read,status,after,small,val,⟨tail,spec,_⟩,rest,_⟩ :=
      readCall ctx atArgs d pc%L.subSuffix (by omega : 684000 + 29839 ≤ v)
    have call : exec v pc%L.readLineNumber (a.put .X30 pc%L.subSuffix) = _ := read
    rw [spec,more (step%L.goSub_20 _),call,rest.resume]
    obtain ⟨l,w,remain,moreGas,scan,fw,last,edge,src⟩ := suffix after
      (rest.reach (h.tokens start).tail.spaces) (by omega : 677150+6700 ≤ g)
    rw [scan]
    exact save (p := p) (status.keep fw) last edge src small ((fw.reg _ (by decide)).trans val) moreGas
  · rw [ite_eq_right d,reference_none atArgs.ok d]
    exact fixLine (p := p) ctx (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Subroutine
