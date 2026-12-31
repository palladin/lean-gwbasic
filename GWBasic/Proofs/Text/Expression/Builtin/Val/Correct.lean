import GWBasic.Proofs.Text.Expression.Builtin.Val.Negate
import GWBasic.Proofs.Text.Expression.Calls.Load
import GWBasic.Proofs.Text.Expression.Builtin.Val.Source
import GWBasic.Proofs.Text.Expression.Builtin.String
import GWBasic.Proofs.Text.Expression.StackMemory

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live SourceAt Correction)
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment body)
open Spec (Code Datum)
open Interactive.Entry.Packed (Holds)
open Temps (At)
open Spec.Session (perform)
open Control.Reference (keep)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d : MachineData} {gas : Nat}
  {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {pending : Spec.Pending}
  {k : Success} {st : Stack}

namespace Builtin

open Calls (Space)

variable {next : Int64} {f : Fn} {c : Context st dst f} {target : Int64} {done : Action.Done Datum}
  {x : String} {i : Word}

namespace Val

open Interactive.Entry (encoded)

variable {e : MachineData} {j p : Nat} {bs : List UInt8} {b : UInt8} {neg : Bool} {v : Spec.Value}

/-! The three stack loads at valDone restore the expression cursor and line number and fetch the saved sign. -/

section
open Interactive.Entry.Scan.Extended.Decimal.Val (afterWarning)

variable {warn : Bool}

structure ReturnedFromVal (s t : CPU.State) (warn : Bool) : Prop where
  low : ∀ {i bs}, bytesAt s i bs → 256 ≤ i → i + bs.length ≤ 63600 → bytesAt t i bs
  high : ∀ {i bs}, bytesAt s i bs → 64000 ≤ i → i + bs.length ≤ 65536 → bytesAt t i bs
  reg : ∀ r ∈ [XReg.X9,.X10,.X11,.X24], t.get r = s.get r
  column : t.get .X13 = if warn then 0 else s.get .X13

theorem returned (h : Protected (afterWarning s warn) t) : ReturnedFromVal s t warn := by
  have pos := h.reg .X13 (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · cases warn <;> exact h.low
  · cases warn <;> exact h.high
  · intro r hr
    rw [h.reg r ((by decide : [XReg.X9,.X10,.X11,.X24] ⊆ Interactive.Entry.Scan.Extended.Decimal.Val.saved) hr)]
    have ne : r ≠ .X13 := by rintro rfl;contradiction
    cases warn <;> simp [afterWarning,get_put,Ne.symm ne]
  · cases warn <;> simpa [afterWarning,get_put] using pos

structure Restored (s t : CPU.State) (warn : Bool) : Prop extends ReturnedFromVal s t warn where
  look : t.get .X1 = s.get .X1
  cursor : t.get .X4 = s.get .X4
  line : t.get .X12 = s.get .X12

theorem restore (h : At n textpc%L.valDone t m) (old : Signed c s d m.data neg)
    (mem : Protected (afterWarning s warn) t) (held : Holds t v) (small : neg = true → v ≠ .integer (-32768))
    (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Restored s r warn ∧ At n textpc%L.functionDone r u ∧
      Holds r (if neg then v.negate else v) ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,ha,ka,ea⟩ := Calls.two h old.sp .X1 .X4 40 old.saved.look old.saved.cursor (gas+6)
  have first := old.keep ka
  obtain ⟨b,hb,kb,eb⟩ := Calls.one ha first.sp .X12 56 first.saved.line (gas+5)
  have second := first.keep kb
  obtain ⟨y,hy,ky,ey⟩ := Calls.one hb second.sp .X0 64 second.sign (gas+4)
  let q := (((t.put .X1 (s.get .X1)).put .X4 (s.get .X4)).put .X12 (s.get .X12)).put .X0 (minusWord neg)
  have fq : Frame t q [.X0,.X1,.X4,.X12] := by unfold q;keep_registers
  obtain ⟨g,r,u,le,fr,last',val,k,eq⟩ := negate hy (neg:=neg) (by simp [get_put]) (held.frame fq) small gas
  refine ⟨g,r,u,le,⟨returned (mem.trans ((Protected.frame fq).trans (.frame fr))),?_,?_,?_⟩,last',val,
    ka.trans (kb.trans (ky.trans k)),ea.trans (eb.trans (ey.trans eq))⟩
  all_goals rw [fr.reg _ (by decide)];simp [get_put]

end

/-! Reconstruct the live program and variables after VAL has reused the input buffer. -/

section
variable {warn : Bool}

def adjusted (env : Runtime) (warn : Bool) :=
  env.move (if warn then 0 else env.column) (by split;decide;exact env.bound)

theorem ReturnedFromVal.stored (fr : ReturnedFromVal s t warn) (mem : Stored shadow s) : Stored shadow t := by
  refine ⟨mem.capacity,(fr.reg _ (by decide)).trans mem.current,?_,
    fr.low mem.listing (by decide) ?_,fr.low mem.idle (by decide) (by decide),mem.typed,?_⟩
  · rw [fr.reg _ (by decide)];exact mem.limit
  · have := mem.capacity;rw [program_size];omega
  · intro j k
    have len (v : Spec.Value) : (valueBytes v).length ≤ 8 := by
      cases v <;> simp [valueBytes,littleEndian]
    have := len (scalar shadow j k)
    have range : 512 ≤ slot j k ∧ slot j k < 876 := by cases k <;> simp [slot] <;> omega
    exact fr.low (mem.values j k) (by omega) (by omega)

theorem active (before : Active w env shadow loc lines pc s m c.p)
    (fr : ReturnedFromVal s t warn) (line : t.get .X12 = s.get .X12)
    (after : At n next t u) (stash : Stash c s m.data u.data) :
    Active w (adjusted env warn) shadow loc lines next t u c.p := by
  have k := stash.kept
  have mem := before.saved
  have vars : Variables env t u.data := mem.variables.keep (by
    intro i lo hi
    have one : bytesAt s i [s.read (.ofNat 64 i)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (fr.low one (by omega) (by simp;omega))).1)
    (k.lower _ _ (by decide) (by decide)) (k.lower _ _ (by decide) (by decide))
  have stack : u.data.regs.SP = UInt64.ofNat c.p := UInt64.toBitVec_inj.mp stash.sp.pointer
  have live : Live w env shadow next t u c.p :=
    ⟨⟨mem.table,mem.cells,mem.fits,k.persistent stash.sp mem.persistent,vars⟩,
      fr.stored before.stored,(fr.reg _ (by decide)).trans before.limit,
      ⟨after.rep,after.area.base,stack,(k.lower _ _ (by decide) (by decide)).trans before.here.slot,
        ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩
  exact ⟨live,before.origin.keep (fr.reg _ (by decide)) line (fr.reg _ (by decide)),
    by cases warn <;> simp [adjusted,Runtime.move,fr.column,before.column],before.frames.preserve
      (fun buf region => fr.low buf (by omega) (by omega))⟩

theorem Restored.source (fr : Restored s t warn) (h : SourceAt w shadow r s loc lines last) :
    SourceAt w shadow r t loc lines last := by
  cases h with
  | direct buf =>
    refine .direct (fr.low buf (by decide) ?_)
    have := Statement.code_bound r.origin
    rw [List.length_append,List.length_singleton]
    omega
  | stored p b m k =>
    exact .stored p ((fr.reg _ (by decide)).trans b) ((fr.reg _ (by decide)).trans m)
      (fr.line.trans k)

theorem bounds (h : Top w env shadow r loc lines last target st n xs pc s m) :
    256 ≤ last - (packed xs).length ∧ last < 63600 := by
  have sub : (packed xs).length ≤ (Statement.code r.origin).length := by
    obtain ⟨ys,e⟩ := h.input.suffix.trans r.suffix
    rw [Statement.code,←e,List.flatMap_append,List.length_append]
    exact Nat.le_add_left _ _
  cases h.source with
  | direct =>
    unfold Fragment.stop
    have := Statement.code_bound r.origin
    omega
  | @stored pre post pos =>
    have fits := (h.active.recordAt pos).fits
    rw [Interactive.Entry.Store.Extended.record_length] at fits
    have lo : 1024 ≤ Control.address pre := Nat.le_add_right _ _
    unfold Control.stop
    change (packed xs).length ≤ (Interactive.Entry.Store.Extended.body r.origin.encoded).length at sub
    omega

theorem waiting (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (fr : Restored s t warn) (after : At n next t u) (stash : Stash c s m.data u.data) :
    Waiting w (adjusted env warn) shadow r loc lines last c n xs next t u := by
  have dep : 196608 + 256 + 128 * (args xs).length ≤ c.p := h.depth
  have offset := c.offset
  refine ⟨h.ok,h.input,fr.source h.source,active h.active fr.toReturnedFromVal fr.line after stash,?_,
    after.area.count, Nat.le_succ_of_le h.capacity,⟨?_,?_,h.stack.floor,?_,stash.frames⟩,h.room,by omega,h.saved.free stash.kept.fields
      ⟨fun buf lo hi => fr.low buf lo (by omega)⟩⟩
  · have cur := h.cursor
    obtain ⟨lo,hi⟩ := bounds h
    refine ⟨cur.fits,cur.size,fr.low cur.data lo ?_,fr.cursor.trans cur.ptr,fr.look.trans cur.head⟩
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact (fr.high h.stack.bytes (by decide) (by have := Stack.limit h.room;omega)).same rfl
  · rw [get_put,ite_eq_left rfl];rfl
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,stash.kept.string slot⟩

end

/-! VAL preserves the surrounding expression on return and uses the original line for radix overflow. -/

def asNumber (act : Spec.Action Spec.Value) : Spec.Action Datum := do
  return .num (← act)

theorem respond (neg warn : Bool) (x : Spec.Value) (done : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (asNumber (reply neg warn x)) done =
      output (message warn) (done env ((adjusted env warn).state w pending) (.num (if neg then x.negate else x))) := by
  cases warn with
  | false => rfl
  | true =>
    rw [asNumber,reply,Action.bind]
    simp only [ite_true]
    rw [Action.bind,Action.write]
    rfl

theorem deliver {act : Spec.Action Spec.Value} (repair : Correction P)
    (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (mem : Memory s t) (old : Signed c s m.data u.data neg)
    (res : Parsed n (budget st xs - 294000) gas t u neg act)
    (cont : Result P w shadow r loc lines last c xs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (asNumber act) done)
      (cycle gas u) := by
  cases res with
  | @ok g y a v warn le fr after upper val small eq =>
    have bound := le
    unfold budget at bound
    obtain ⟨j,rfl⟩ := splitGas g 7
    have saved := old.keep upper
    obtain ⟨l,z,b,low,restored,last',held,kept,run⟩ :=
      restore after saved ((mem.toProtected.warn warn).trans fr) val small j
    have wait := waiting h restored last' (saved.toStash.keep kept)
    rw [respond,eq]
    apply Interactive.Entry.output_match
    unfold cycle
    rw [run]
    exact cont wait ⟨.num held,fun _ => nofun⟩ (by omega)
  | error le fr after upper number eq =>
    rw [eq]
    have live := active h.active (returned (warn:=false) (mem.toProtected.trans fr)) (number.trans mem.line) after
      (old.toStash.keep upper)
    exact live.fail repair .overflow pending (by unfold budget at le;omega)

theorem body (repair : Correction P) : StringBody P .val textpc%L.parseValue_4 := by
  intro w shadow env r loc lines last target dst st n xs s m x i gas c pending done h slot ptr _ enough cont
  change budget st xs + 495000 + 569 ≤ gas at enough
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,ha,ka,saved,ea⟩ := save h j
  have old : Stash c s m.data a.data := ⟨Space.live ha,saved,ha.stack.native,ka⟩
  obtain ⟨k,rfl⟩ := splitGas j 3068
  obtain ⟨l,y,b,le,fy,hb,input,kb,eb⟩ := copy ha (ka.string slot) ptr k
  obtain ⟨q,rfl⟩ := splitGas l 7
  obtain ⟨g,t,u,low,ft,last',sign,buf,eq⟩ := signs hb (old.keep kb) input q
  have res : Parsed n (budget st xs - 294000) g t u (minus (clean x)) (Spec.Expression.val x) := by
    rw [parsedText slot]
    exact dispatch last' buf (noSpace x) (unsignedSign _) (by unfold budget at enough ⊢;omega)
  rw [ea,eb,eq]
  exact deliver repair h (fy.trans ft) sign res cont

theorem correct (repair : Correction P) : Operation P .val :=
  unary repair rfl (string (next := textpc%L.parseValue_4) repair (.inr (.inr rfl))
    (fun s => textstep%L.parseValue s) (body repair))

end Val
end Builtin
end GWBasic.Proofs.Text.Expression
