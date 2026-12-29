import GWBasic.Proofs.Interactive.Input.Sign
import GWBasic.Proofs.Interactive.Assignment.Store

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces targets Variable)
open Packed
open Expression.Scalar (letter noName parsedName)
open Assignment (name)

variable {m : CPU.State} {gas stop budget : Nat} {xs ys tail : Code} {v : Value}
  {names : List Variable} {req : Spec.Request}

/-- X3 walks the names, X4 walks the corresponding answer fields.
The suffix of the program after INPUT stays fixed across both walks. -/
structure Names (xs body : Code) (names : List Variable) : Prop where
  parse : ∃ n, targets.loop n (splitArgs (spaces xs)).1 = some names
  rest : (splitArgs xs).2 = body

theorem Names.nonempty (h : Names xs tail names) : names ≠ [] := by
  obtain ⟨n,parsed⟩ := h.parse
  cases n with
  | zero => contradiction
  | succ n =>
    rw [targets.loop] at parsed
    generalize Spec.variable? _ = opt at parsed
    cases opt with
    | none => contradiction
    | some pair =>
      obtain ⟨v,args⟩ := pair
      cases args with
      | nil => cases parsed; simp
      | cons x args =>
        by_cases eq : x = .char ','
        · subst x; cases e : targets.loop n (spaces args) <;> simp [e] at parsed
          simp [← parsed]
        simp [eq] at parsed

theorem initialNames (h : TargetsAt req stop xs m) : Names xs req.resume.body req.names := by
  refine ⟨⟨(splitArgs xs).1.length,?_⟩,h.rest⟩
  have parse := h.names
  unfold targets at parse
  by_cases space : head xs = 32
  · obtain ⟨ys,rfl⟩ := (head_space h.buf.ok).mp space
    rw [split_cons _ (by decide) (by decide) (by decide)] at parse
    contradiction
  rwa [spaces_eq space]

inductive Remaining (body : Code) : Code → List Variable → Prop where
  | last {xs : Code} (edge : Boundary xs body) : Remaining body xs []
  | more {xs : Code} {names : List Variable} (h : Names xs body names) : Remaining body (.char ',' :: xs) names

theorem Names.restOf {v : Variable} (h : Names xs tail names)
    (sp : Spec.variable? (splitArgs (spaces xs)).1 = some (v,(splitArgs ys).1))
    (used : Expression.Consumed (spaces xs) ys) :
    ∃ rest, names = v :: rest ∧ Remaining tail ys rest := by
  have saved := used.rest.trans ((congrArg Prod.snd (split_spaces xs)).trans h.rest)
  obtain ⟨n,eq⟩ := h.parse
  cases n with
  | zero => contradiction
  | succ n =>
    rw [targets.loop,sp] at eq
    by_cases last : (splitArgs ys).1 = []
    · rw [last] at eq
      cases eq
      exact ⟨[],rfl,.last (saved ▸ split_boundary_part last)⟩
    by_cases more : ∃ zs, ys = .char ',' :: zs
    · obtain ⟨zs,rfl⟩ := more
      rw [split_cons _ (by decide) (by decide) (by decide)] at eq saved
      cases parse : targets.loop n (spaces (splitArgs zs).1) with
      | none => simp [parse] at eq
      | some vs =>
        simp [parse] at eq
        exact ⟨vs,eq.symm,.more ⟨⟨n,by rw [split_spaces]; exact parse⟩,saved⟩⟩
    have no := mt (splitChar ys (c := ',') (by decide) (by decide)).mp more
    generalize (splitArgs ys).1 = args at *
    cases args with
    | nil => contradiction
    | cons x args =>
      have ne : x ≠ .char ',' := fun e => no ⟨args,by rw [e]⟩
      simp [ne] at eq

theorem readName (cur : Cursor stop (spaces xs) m) (src : Reach xs)
    (h : Names xs tail names) (pc : Int64) (lo : budget+6*size (spaces xs)+24 ≤ gas) :
    ∃ g t ys i kind rest, budget + 6*size ys ≤ g ∧
      exec gas pc%L.scalar (m.put .X30 pc.toUInt64.toBitVec) = exec g pc t ∧
      Frame m t targetRegs ∧ Cursor stop ys t ∧ Reach ys ∧ weight ys < weight xs ∧
      names = name i kind :: rest ∧ Remaining tail ys rest ∧ t.get .X19 = .ofNat 64 (slot i kind) := by
  have valid : letter (head (spaces xs)) := by
    apply Decidable.byContradiction
    intro bad
    obtain ⟨n,eq⟩ := h.parse
    cases n with
    | zero => contradiction
    | succ => rw [targets.loop,noName cur src.spaces bad] at eq; contradiction
  have weightLe := weight_le (show spaces xs <:+ xs from List.dropWhile_suffix _)
  have shape := src.spaces
  have test := valid
  unfold letter at test
  obtain ⟨zs,eq⟩ := (head_char (b := head (spaces xs)) cur.ok (by omega) (by omega)).mp rfl
  generalize head (spaces xs) = b at valid eq
  have between : 65 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat < 91 := by
    rw [Reader.char_code]; exact valid
  rw [eq] at cur shape lo weightLe
  rw [size_cons,show (tokenBytes (.char (Char.ofNat b.toNat))).length = 1 from rfl] at lo
  obtain ⟨k,rfl⟩ : ∃ k, gas = k+6*size zs+24 := ⟨gas-(6*size zs+24),by omega⟩
  obtain ⟨g,t,ys,kind,i,left,run,fr,next,sp,ch,_,addr⟩ :=
    Expression.Scalar.call cur shape between pc k
  have parse := parsedName shape between sp
  have used := sp.used
  have wt := used.weight
  rw [← eq] at parse used
  obtain ⟨rest,done,after⟩ := h.restOf parse used
  rw [ch] at done
  exact ⟨g,t,ys,i,kind,rest,by omega,run,fr,next,sp.shape,by omega,done,after,addr⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Input
