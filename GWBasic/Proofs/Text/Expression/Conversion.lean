import GWBasic.Proofs.Text.Expression.OpenGroup
import GWBasic.Proofs.Text.Expression.Warning
import GWBasic.Proofs.Interactive.Conversion.Warnings

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (Shape packed head space_free size)
open Statement (Fragment Cursor)
open Control (Tail Tokens Correction)
open Spec (Code spaces Datum)
open Record (unpack)
open Interactive.Entry.Packed (Holds)
open Screen (Aligned)
open Temps (At Init)
open Spec.Session (perform)
open Control.Reference (keep)
open Spec.Expression (parse primary)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {a n need : Nat} {c : Char} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Convert

open Spec (NumericType Value Keyword)
open Interactive.Entry.Packed (width)

variable {kind : NumericType}

/-! Decode the three conversion keywords from their actual bytes
and identify the opening parenthesis in the source expression. -/

def name : NumericType → Keyword
  | .integer => .cint
  | .single => .csng
  | .double => .cdbl

theorem decoded (valid : Tokens xs) (test : Unary.conversion (head xs) = some kind) :
    ∃ ys, xs = .keyword (name kind) :: ys := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    refine ⟨xs,?_⟩
    cases t with
    | keyword v => cases v <;> first | contradiction | rw [←Option.some.inj test];rfl
    | char c =>
      have no : ∀ b : UInt8, (b.toNat ≤ 126 ∨ Statement.marker b) →
          Unary.conversion b = none := by decide +kernel
      have same := Interactive.Entry.Store.Extended.printable_byte (valid.ok c (by simp))
      have bad := no c.toNat.toUInt8 ((valid.known c (by simp)).imp_left (by rw [same];exact id))
      cases bad.symm.trans test
    | numeric v => cases v <;> contradiction
    | _ => contradiction

theorem source (h : Input r (.keyword (name kind) :: xs)) :
    Input r (spaces xs) ∧ Consumed (.keyword (name kind) :: xs) (spaces xs) ∧
      args (.keyword (name kind) :: xs) = .keyword (name kind) :: args xs := by
  have shape : Shape .code (.keyword (name kind) :: unpack xs) := h.shape
  have tail : Tail r xs := h.toTail.drop (by cases kind <;> exact shape.step)
  have valid := tail.toTokens
  have start : args (.keyword (name kind) :: xs) = .keyword (name kind) :: args xs := by cases kind <;> rfl
  have align : Aligned xs := by
    obtain ⟨k,t,cs,ok,start⟩ := h.aligned
    exact KeywordEnd.following (key := name kind) (by cases kind <;> decide)
      (by cases kind <;> decide) ok [] start.symm
  have le : (spaces (args xs)).length ≤ (args xs).length := (List.dropWhile_suffix _).length_le
  refine ⟨⟨tail.spaced,align.spaces,space_free _⟩,⟨?_,?_,?_,(Taken.one start).spaced⟩,start⟩
  · rw [start,List.length_cons,trimmed valid];omega
  · have := valid.length
    change size (spaces xs) < size xs + 1
    omega
  · rw [sameRest valid]
    cases kind <;> rfl

theorem parseAs (w : Spec.Workspace) (fuel : Nat) (kind : NumericType) (valid : Tokens xs) :
    primary w (fuel+1) (.keyword (name kind) :: args xs) =
      match args (spaces xs) with
      | .char '(' :: ts => parse w fuel 0 ts >>= Group.result (some kind)
      | _ => throw (.basic .syntaxError) := by
  rw [trimmed valid]
  cases kind <;> simp only [name] <;> rw [primary]
  all_goals
    generalize spaces (args xs) = ts
    split
    · rfl
    · rename_i no
      split
      · exact False.elim (no _ rfl)
      · rfl

/-! Advance past CINT, CSNG or CDBL. Only a left parenthesis
permits the destination byte to be put on the operator stack. -/

section
open Interactive.Entry (compared compared_eq)

verify_text L.conversionCall .. L.conversionCall_12

theorem entry (h : Top w env shadow r loc lines last dst st n (.keyword (name kind)::xs)
      textpc%L.conversionCall s m)
    (init : Init s) (tag : s.get .X8 = width kind) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n (spaces xs)
        (if head (spaces xs) = 40 then textpc%L.conversionCall_12 else textpc%L.syntax) t u ∧
      Init t ∧ t.get .X8 = CPU.widen (Group.code (some kind)) ∧
      Console.cycle .terminal (gas+2+Temps.skipCost xs) (.running none m) =
        Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := source h.input
  have tokens := h.input.toTail.toTokens.tail
  have cur : Cursor last (head (.keyword (name kind)::xs)::packed xs) s := h.cursor
  obtain ⟨q,a,fq,atQ,look,k,x⟩ := h.machine.next (dst := textpc%L.conversionCall_4)
    tokens cur (textstep%L.conversionCall _) (gas+2)
  let t := compared q .X1 40
  have eq : (!t.equal) = true ↔ head (spaces xs) ≠ 40 := by
    simp only [t,compared_eq,look.head,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 40))
  have path := (Control.Path.more (gas := 1) (textstep%L.conversionCall_4 q)).trans
    (Control.Path.more (gas := 0) (textstep%L.conversionCall_8 t))
  simp only [eq,ite_not] at path
  obtain ⟨u,last,k',y⟩ := atQ.path path gas
  have ft : Frame s t Control.Path.nextRegs := fq.cmp
  have := used.shorter
  have top := h.advance ft last (.upper (k.trans k')) input (keep look (Frame.refl (rs := [])).cmp)
    (by have := h.capacity;omega)
  exact ⟨t,u,top,⟨(ft.reg _ (by decide)).trans init.sign,(ft.reg _ (by decide)).trans init.mantissa,
    (ft.reg _ (by decide)).trans init.width,(ft.reg _ (by decide)).trans init.exponent⟩,
    ((ft.reg _ (by decide)).trans tag).trans (by cases kind <;> rfl),x.trans y⟩

theorem push (h : Top w env shadow r loc lines last dst st n (.char '('::ys)
      textpc%L.conversionCall_12 s m)
    (tag : s.get .X8 = CPU.widen b) (gas : Nat) :
    ∃ t u, Frame s t [.X1] ∧ At n textpc%L.pushOperator t u ∧ CPU.PreservesUpper m.data u.data ∧
      t.get .X1 = CPU.widen b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨u,after,kept,x⟩ := h.machine.step (textstep%L.conversionCall_12 s) gas
  exact ⟨_,u,Frame.refl.put (by decide),after,kept,by rw [get_put,ite_eq_left rfl,tag],x⟩

end

/-! Numeric conversions can succeed, fail, or warn and resume with
a saturated single. Preserve the output that precedes the resumption. -/

section
open Interactive.Entry.Scan.Extended (region exec)
open Interactive.Entry.Scan.Extended.Conversion (Delivery atomSite)
open Spec (Evaluation)

def result (e : Evaluation Value) (xs : Code) : Spec.Action (Datum × Code) := do
  return (.num (← Spec.Action.liftEval e), xs)

theorem warns (x : Value) (xs : Code) (k : Success) :
    perform .terminal (env.state w pending) loc env (result (.overflow (.ok x)) xs) k =
      output "Overflow\r\n".toUTF8.data.toList (k env (env.reset.state w pending) (.num x,xs)) := by
  rw [result,Spec.Action.liftEval,Action.bind,Action.bind,Action.write]
  rfl

theorem delivery {e : Evaluation Value}
    (repair : Correction P) (pending : Spec.Pending) (k : Success)
    (used : Consumed xs ys)
    (h : Top w env shadow r loc lines last dst st n ys textpc%L.numericPop_28 s m)
    (out : Delivery s t textpc%L.atomEnd need (exec gas textpc%L.numericPop_28 s) e)
    (le : budget st ys ≤ need) (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (result e (args ys)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have final : region.cut textpc%L.atomEnd = true := by decide +kernel
  cases out with
  | ok fr val path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit final need t))
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact cont used (h.move fr after kept) ⟨.num val,fun _ => nofun⟩ le
  | error fr path =>
    have err : region.cut textpc%L.overflow = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit err need t))
    have after : At n textpc%L.overflow t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact (h.move fr after kept).active.fail repair .overflow pending (by unfold budget at le;omega)
  | warning fr column val path =>
    unfold Spec.emit exec at path
    rw [Block.exit final need t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region := region) h.machine.rep path
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same,warns]
    exact Interactive.Entry.output_match _
      (cont used (h.update fr after kept 0 (Nat.zero_le _) column) ⟨.num val,fun _ => nofun⟩ le)

theorem applied (repair : Correction P) : Group.Applied P (some kind) := by
  intro w shadow env r loc lines last dst st n xs ys s m v gas pending k used h val tag ready enough cont
  cases v with
  | str str =>
    exact False.elim (by cases kind <;> contradiction)
  | num v =>
    have holds : Holds s v := by cases val.result with | num a => exact a
    have dest : s.get .X8 = width kind := tag.trans (by cases kind <;> rfl)
    obtain ⟨g,rfl⟩ := splitGas gas 403
    obtain ⟨i,t,le,out⟩ := atomSite.run holds dest g
    have pc : Stack.dest (Group.code (some kind)) = textpc%L.numericPop_28 := by cases kind <;> rfl
    rw [pc] at h
    exact delivery repair pending k used h out (by omega) cont

end

/-! Enter, evaluate and return from all three numeric conversion
keywords in both direct commands and stored program lines. -/

theorem evaluated (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (used : Consumed xs ys)
    (h : Top w env shadow r loc lines last dst st n ys
      (if head ys = 40 then textpc%L.conversionCall_12 else textpc%L.syntax) s m)
    (init : Init s) (tag : s.get .X8 = CPU.widen (Group.code (some kind)))
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st ys + 1 ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (match args ys with
       | .char '(' :: ts => parse w fuel 0 ts >>= Group.result (some kind)
       | _ => throw (.basic .syntaxError)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases openParen : head ys = 40
  case neg =>
    rw [ite_eq_right openParen] at h
    have no : ¬∃ ts, args ys = .char '(' :: ts := mt (h.input.toTail.toTokens.begins 40).mpr openParen
    split
    · rename_i eq
      exact False.elim (no ⟨_,eq⟩)
    · exact h.active.syntaxError repair pending (by unfold budget at enough;omega)
  rw [ite_eq_left openParen] at h
  obtain ⟨ts,rfl⟩ : ∃ ts, ys = .char '(' :: ts := Control.Path.symbol h.input.toTail.toTokens openParen
  obtain ⟨_,paren,start⟩ := h.input.punct (by decide)
  obtain ⟨g,rfl⟩ := splitGas gas 1
  obtain ⟨t,u,fr,last,kept,op,eq⟩ := push h tag g
  rw [eq,start]
  exact Group.enter repair (applied repair) sub pending k h init fr last kept op
    (used.trans paren) depth (by omega) cont

theorem correct (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs textpc%L.conversionCall s m)
    (init : Init s) (test : Unary.conversion (head xs) = some kind) (tag : s.get .X8 = width kind)
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,rfl⟩ := decoded h.input.toTail.toTokens test
  obtain ⟨_,used,start⟩ := source h.input
  have tokens := h.input.toTail.toTokens.tail
  have pay : budget st (spaces xs) + 1 + 2 + Temps.skipCost xs ≤ gas := by
    have := used.shorter
    have := tokens.length
    unfold budget at enough ⊢
    rw [show size (.keyword (name kind)::xs) = size xs + 1 from rfl] at enough
    unfold Temps.skipCost;omega
  obtain ⟨g,rfl⟩ := splitGas gas (2+Temps.skipCost xs)
  obtain ⟨t,u,top,next,op,eq⟩ := entry h init tag g
  rw [←Nat.add_assoc,eq,start,parseAs w fuel kind tokens]
  exact evaluated repair sub pending k used top next op depth (by omega) cont

end Convert
end GWBasic.Proofs.Text.Expression
