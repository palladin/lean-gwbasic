import GWBasic.Proofs.Text.LineInput.Prompt

/-! Only the prompt contents are emitted. The closing quote is read but produces no output event. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)


abbrev touched : List XReg := [.X2,.X0,.X30]

private theorem empty (a : Cycle State) : output [] a = a := rfl
private theorem cons {x y z a : Cycle State} (e1 : x = y) (e2 : y = output [b] z) (e3 : z = output bs a) :
    x = output (b::bs) a :=
  e1.trans (e2.trans ((congrArg (output [b]) e3).trans (Entry.Flow.output_append [b] bs a).symm))

theorem display (h : Active w env shadow loc lines textpc%L.linePrompt s m)
    (count : Count m.data n) (ptr : s.get .X2 = .ofNat 64 i) (fit : i+1+bs.length < 65536)
    (buf : bytesAt s (i+1) (bs++[34])) (clear : 34 ∉ bs) (gas : Nat) :
    ∃ t u, Frame s t touched ∧ Active w env shadow loc lines textpc%L.lineWait t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7*bs.length+4) (.running none m) = output bs (Console.cycle .terminal gas (.running none u)) := by
  induction bs generalizing i s m with
  | nil =>
    obtain ⟨t,u,fr,last,_,_,high,eq⟩ := fetch h count ptr fit (bytesAt.cons.mp buf).1 gas
    rw [ite_eq_left rfl] at last
    exact ⟨t,u,fr.weaken (by decide),last,high,eq.trans (empty _).symm⟩
  | cons b bs ih =>
    rw [List.length_cons] at fit ⊢
    simp only [List.mem_cons,not_or] at clear
    let k := gas+7*bs.length+4
    obtain ⟨value,tail⟩ := bytesAt.cons.mp buf
    obtain ⟨v,a,fr,ha,next,byte,ka,ea⟩ := fetch h count ptr (by omega) value (k+3)
    rw [ite_eq_right (Ne.symm clear.1)] at ha
    obtain ⟨q,c,fq,hc,kc,ec⟩ := emit ha byte k
    have same : Frame s q touched := (fr.weaken (by decide)).trans (fq.weaken (by decide))
    have cnt : Count c.data n := ((ka.trans kc).memory _ _ (by decide) (by decide)).trans count
    obtain ⟨t,u,ft,last,ku,eu⟩ := ih hc cnt ((fq.reg _ (by decide)).trans next)
      (by omega) (tail.same same.mem) clear.2
    refine ⟨t,u,same.trans ft,last,ka.trans (kc.trans ku),?_⟩
    rewrite [show gas+7*(bs.length+1)+4 = k+3+4 by unfold k;omega]
    exact cons ea ec eu

theorem outputPrompt (h : Active w env shadow loc lines textpc%L.lineTarget_28 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (count : Count m.data n)
    (msg : Prompt r last (s.get .X2) prompt) (enough : 9000 ≤ gas) :
    ∃ k t u, 5 ≤ k ∧ Frame s t touched ∧ Active w env shadow loc lines textpc%L.lineWait t u ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal gas (.running none m) = output (encoded prompt) (Console.cycle .terminal k (.running none u)) := by
  obtain ⟨g,rfl⟩ := splitGas gas 1
  have init : At n textpc%L.lineTarget_28 s m := ⟨h.here.rep,Expression.Temps.Area.live h count⟩
  obtain ⟨a,ha,ka,ea⟩ := init.branch false .X2 "lineWait" textpc%L.lineWait g
  have next := h.keep (rs:=[]) Frame.refl (h.toLive.move (rs:=[]) Frame.refl ha.rep ka)
  rw [ea]
  generalize eq : s.get .X2 = ptr at msg next
  cases msg with
  | none =>
    rw [ite_eq_left (by decide)] at next
    exact ⟨g,s,a,by omega,.refl,next,ka,(empty _).symm⟩
  | @quoted zs tail msg suffix bytes clear =>
    obtain ⟨addr,site,_⟩ := ch.atSite
    obtain ⟨low,high,buf⟩ := buffer (env:=env) h.toLive site suffix
    have len : (packed zs).length ≤ 1275 := by
      obtain ⟨pre,e⟩ := suffix.trans r.suffix
      have l := Statement.code_bound r.origin
      rw [Statement.code,←e,List.flatMap_append,List.length_append] at l
      exact Nat.le_trans (Nat.le_add_left _ _) l
    let i := positionOf last zs
    have bot : 1024 ≤ i := low
    have top : i ≤ last := Nat.sub_le _ _
    have nz : ¬Control.ZeroBranch.take false (.ofNat 64 i) = true := by
      simp only [Control.ZeroBranch.take,Bool.false_eq_true,ite_false,beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat]
      change ¬i%2^64 = 0;omega
    rw [ite_eq_right nz] at next
    change bytesAt s i (packed zs++[0]) at buf
    rw [bytes,List.cons_append,List.append_assoc,List.cons_append] at buf
    have raw := (bytesAt.cons.mp buf).2
    rw [←List.singleton_append,←List.append_assoc] at raw
    have span := (bytesAt.append.mp raw).1
    rw [bytes,List.length_cons,List.length_append,List.length_cons] at len
    obtain ⟨k,rfl⟩ := splitGas g (7*(encoded prompt).length+4)
    have cnt : Count a.data n := (ka.memory _ _ (by decide) (by decide)).trans count
    obtain ⟨t,u,fr,last',ku,eu⟩ := display next cnt eq (by change i+1+_ < _;omega) span clear k
    exact ⟨k,t,u,by omega,fr,last',ka.trans ku,eu⟩

end GWBasic.Proofs.Text.LineInput
