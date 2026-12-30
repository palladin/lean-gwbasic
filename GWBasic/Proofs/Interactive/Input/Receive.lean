import GWBasic.Proofs.Interactive.Input.Retry

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Reader (chars)
open Spec.Tokenizer (scanLine)

variable {s : Spec.State} {req : Spec.Request} {m : CPU.State} {xs : List UInt8}

def finish (s : Spec.State) (req : Spec.Request) (cs : Spec.Code) :=
  match Spec.fields req.names cs with
  | none => retry s req
  | some pairs => Spec.receive.commit .terminal req s pairs

/-- Contract at the first instruction of the field validation pass.
The whole answer is tokenized, and the saved statement and the first
target are once again available. -/
def Pass : Prop := ∀ {s req cs gas m}, Ready s req cs m → 2350000 ≤ gas →
  Sim (finish s req cs) (exec gas pc%L.inputPass m)

private theorem warnings {x y} (h : Sim x y) (n : Nat) :
    Sim (Nat.repeat (Spec.emit "Overflow\r\n") n x) (Nat.repeat Scan.warning n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Match.output _ ih

private theorem interpret (s : Spec.State) (req : Spec.Request) (xs : List UInt8)
    (col : s.column = 0) :
    Spec.receive .terminal s req xs =
      match normalized .start xs with
      | none => retry s req
      | some ys =>
        Nat.repeat (Spec.emit "Overflow\r\n") (scanLine (chars ys)).2
          (finish s req (scanLine (chars ys)).1) := by
  have eq : {s with column := 0} = s := by rw [← col]
  unfold Spec.receive Spec.receiveWith
  rw [eq]
  simp only [← show chars xs = xs.map (Char.ofNat ·.toNat) from rfl, normalized_spec]
  cases normalized .start xs <;> rfl

theorem receive (fixLine : Correction) (pass : Pass) (wait : Waiting s req m) (ok : LineOK xs) :
    Sim (Spec.receive .terminal s req xs) (Model.execute none (CPU.submit m xs)) := by
  have beginAt : Model.execute none (CPU.submit m xs) =
      exec ((slice - 14) + 14) pc%L.Lsubmit (CPU.submit m xs) := by
    have same : located pc%L.Lsubmit (CPU.submit m xs) = CPU.submit m xs := by
      unfold located
      conv => lhs; arg 1; rw [← submit_pc m xs]
    rw [exec, segment, same]
    rfl
  obtain ⟨old,a,stop,row,cs,ds,rfl,act,ori,buf,src,mem,parse,rest,var,reach,ptr,names,tail,
    flag,curr,last⟩ := wait
  let st := {old with column := 0,pending := .answer req}
  have saved : ∀ {u : CPU.State}, Intact a u → u.get .X13 = 0 → Suspension st req u :=
    fun k z => ⟨old,a,stop,row,cs,ds,rfl,act,ori,buf,src,mem,parse,rest,var,reach,ptr,names,tail,k,z⟩
  obtain ⟨u,first,keep,zero,row⟩ := submit flag act.stored.idle curr last ok (slice-14)
  have size : xs.length ≤ 255 := ok.bound
  obtain ⟨g,b,left,fb,run⟩ := filter row ok (by unfold slice; omega :
    3134100+27+27*xs.length ≤ slice-14)
  have k := keep.trans fb.intact
  have z := (fb.regs .X13 (by decide)).trans zero
  rw [beginAt,first,interpret st req xs rfl]
  cases eq : normalized .start xs with
  | none =>
    rw [eq] at run
    change exec _ _ _ = exec _ _ _ at run
    rw [run]
    exact redo fixLine (saved k z) (by omega)
  | some ys =>
    rw [eq] at run
    obtain ⟨next,atRow⟩ := run
    rw [List.nil_append] at atRow
    have limit : b.get .X11 = .ofNat 64 (1024+Spec.used old.work.lines) := by
      rw [k.limit,act.limit,Store.start,Store.records,program_size]
    obtain ⟨l,c,fuel,scan,kc,reset,ans⟩ :=
      tokenize atRow (normalLine ok eq) (noSpaces _ eq) (k.stored act.stored) limit z
        (by omega : 2350032+784000 ≤ g)
    obtain ⟨i,t,spare,restore,h⟩ := ready (saved (k.trans kc) reset) ans
      (by omega : 2350000+32 ≤ l)
    rw [next,scan,restore]
    exact warnings (pass h spare) _

end GWBasic.Proofs.Interactive.Entry.Flow.Input
