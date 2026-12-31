import GWBasic.Proofs.Text.LineInput.Prompt

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt)
open Interactive.Entry (Frame get_put compared compared_eq splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code Symbol Binding)
open Statement (Fragment Cursor)
open Expression (Input args rest budget)
open Expression.Temps (Count At)
open ImageIndex (code)
open Expression.Symbols
open Interactive.Entry.Flow (packed)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Interactive.Entry.Store.Extended (CodeOK)
open Entry.Flow renaming address → positionOf
open Control.Stack (buffer origin)
open Entry (encoded output_match)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {e : MachineData} {dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {p q : Word} {xs : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {bs : List UInt8} {reg : XReg} {line : List UInt8} {flag : UInt8}
  {v : CPU.State} {y : MachineState} {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat}
  {prompt : String}

/-! Only the prompt contents are emitted. The closing quote is read but produces no output event. -/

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

/-! Save the destination separately from the cursor. The editing invariant covers any future legal line and every transferred machine state. -/

def request (loc : Option Nat) (lines : List Spec.Line) (prompt : String) : Assignment.Destination :=
  fun tail sym ix xs env st =>
    if sym.kind.isNone then
      output (encoded prompt) (.pure (.next (context env st prompt sym ix ⟨loc,tail,lines⟩ (!xs.isEmpty) ⟨.editing,[]⟩)))
    else lift env (Spec.report .terminal st loc .typeMismatch)

theorem wait (inc : Includes P) (h : Active w env shadow loc lines textpc%L.lineTarget_28 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (count : Count m.data n) (slot : HasWord m.data 66024 pos)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (array : sym.scalar ix = none)
    (kind : sym.kind = none) (msg : Prompt r last (s.get .X2) prompt) (enough : 9000 ≤ gas) :
    Matches (Related P) (request loc lines prompt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨g,t,u,left,fr,hu,ku,eu⟩ := outputPrompt h ch count msg enough
  obtain ⟨k,rfl⟩ := splitGas g 5
  obtain ⟨q,a,fq,ha,ka,y,park,ea⟩ := Answer.lineWait hu k
  rw [request,kind,ite_eq_left (by rfl),eu,ea]
  apply output_match
  have cnt : Count a.data n := ((ku.trans ka).memory _ _ (by decide) (by decide)).trans count
  have dst : HasWord a.data 66024 pos := ((ku.trans ka).memory _ _ (by decide) (by decide)).trans slot
  let next : Spec.Cursor := ⟨loc,rest xs,lines⟩
  let initial := context env (env.state w pending) prompt sym ix next (!(args xs).isEmpty) ⟨.editing,[]⟩
  exact .next (.editing (w:=.answer (env.state w pending) ⟨prompt,[],next⟩) (ctx:=initial)
    LineOK.empty Reader.empty_editor (park.nonzero (by decide))
    (fun _ _ ok sent => inc (.answer (pending:=pending) (prompt:=prompt) ha (ch.same (fq.mem.trans fr.mem))
      cnt dst chosen array kind park ok sent)))

theorem beginWait (inc : Includes P) (h : Active w env shadow loc lines textpc%L.lineTarget_16 s m)
    (ok : CodeOK r.encoded.body) (input : Input r xs) (src : SourceAt w shadow r s loc lines last)
    (cur : Cursor last (packed xs) s) (count : Count m.data n) (dst : s.get .X19 = .ofNat 64 pos)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (array : sym.scalar ix = none)
    (kind : sym.kind = none) (msg : Prompt r last (s.get .X2) prompt) (enough : 9030 ≤ gas) :
    Matches (Related P) (request loc lines prompt (rest xs) sym ix (args xs) env (env.state w pending))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 30
  obtain ⟨start,eq⟩ := Terminal.saveWord h .X19 488 dst (k+29)
  obtain ⟨g,t,u,left,hu,two,ch,high,run⟩ := save start ok input src cur k
  have cnt : Count u.data n := (high.memory _ _ (by decide) (by decide)).trans
    ((High.other (p:=66024) m.data (.ofNat 64 pos) 8 (by decide) (by decide) (by decide)).trans count)
  have slot : HasWord u.data 66024 pos := (high.memory _ _ (by decide) (by decide)).trans (High.read ..)
  rw [eq,run]
  rw [←two] at msg
  exact wait inc hu ch cnt slot chosen array kind msg (by omega)

/-! Use the shared assignment lookup, retaining the opening quote pointer through arbitrary target subscripts. Reject a numeric destination before emitting the prompt. -/

open Expression (Caller)
open Evaluation (focus)

verify_text L.lineTarget .. L.lineTarget_12

theorem found (inc : Includes P) (msg : Prompt r last p prompt) :
    Assignment.Found P w shadow r loc lines last textpc%L.lineTarget_8 {two:=some p} pending
      (request loc lines prompt) := by
  intro dst env n xs s m sym ix pos gas h place addr width enough
  unfold budget at enough
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let c := compared s .X15 1
  have fr : Frame s c [] := Frame.refl.cmp
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineTarget_8 _) (k+1)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.lineTarget_12 c) k
  have test : c.equal = sym.kind.isNone := by
    rw [compared_eq,width]
    cases sym.kind with
    | none => rfl
    | some ty => cases ty <;> rfl
  rw [test] at hb
  rw [ea,eb]
  have next := h.move fr hb (ka.trans kb)
  cases kind : sym.kind with
  | none =>
    rw [kind,ite_eq_right (by decide)] at next
    cases place with
    | bank _ _ _ numeric => exact nomatch kind.symm.trans numeric
    | named array chosen =>
      have ptr : c.get .X2 = p := next.saved.reg p rfl
      rw [←ptr] at msg
      exact beginWait inc (focus next).active next.ok next.input next.source next.cursor next.counter
        ((fr.reg _ (by decide)).trans addr) chosen array kind msg (by omega)
  | some ty =>
    rw [kind,ite_eq_left (by rfl)] at next
    rw [request,kind,ite_eq_right (by simp)]
    exact next.active.fail Control.Repair.correction .typeMismatch pending (by omega)

def resolve (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (prompt : String) (xs : Code) :=
  perform .terminal (env.state w pending) loc env (Spec.Expression.target w (args xs))
    (Assignment.resolveTarget w loc (request loc lines prompt) (rest xs))

theorem lookup (inc : Includes P) (h : Focus w env shadow r loc lines last 0 xs textpc%L.lineTarget s m)
    (msg : Prompt r last (s.get .X2) prompt) (enough : budget {} xs+3 ≤ gas) :
    Matches (Related P) (resolve w env pending loc lines prompt xs)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  obtain ⟨a,ha,ka,ea⟩ := h.machine.step (textstep%L.lineTarget _) (k+2)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.lineTarget_4 _) (k+1)
  obtain ⟨c,hc,kc,ec⟩ := hb.step (textstep%L.named _) k
  let t := ((s.put .X6 64000).put .X30 textpc%L.lineTarget_8).put .X3 0
  have fr : Frame s t [.X6,.X30,.X3] := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have saved : Caller.Live {two:=some (s.get .X2)} env t c.data :=
    ⟨fun x eq => (fr.reg .X2 (by decide)).trans (Option.some.inj eq),by simp⟩
  have top := (h.move fr hc (ka.trans (kb.trans kc))).withCaller (by simp [t,get_put]) saved
  rw [resolve,ea,eb,ec]
  exact Evaluation.lookup top (by simp [t,get_put,flag])
    (by simp [t,CPU.returnPC,get_put];rfl) (by omega) (Assignment.afterNameWith (found inc msg))

end GWBasic.Proofs.Text.LineInput
