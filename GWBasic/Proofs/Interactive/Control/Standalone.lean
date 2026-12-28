import GWBasic.Proofs.Interactive.Control.Split

/-! END, NEW, STOP and SYSTEM have the same grammar. They may be
followed by a comment or colon, but never by an argument. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Keyword Statement spaces)
open Spec.Parser (command standalone)

verify_pc 5048 .. 5216
verify_pc 7124 .. 7192

def boundaryTests (pc : Int64) : List Test.Case :=
  [⟨.eq, 0, pc⟩, ⟨.eq, 39, pc⟩, ⟨.eq, 58, pc⟩]

theorem testBoundary (dest fallback : Int64) (b : UInt8) :
    Test.select fallback (CPU.widen b) (boundaryTests dest) =
    if b = 0 ∨ b = 39 ∨ b = 58 then dest else fallback := by
  have cmp (v : UInt8) : (CPU.widen b == CPU.widen v) = true ↔ b = v := by
    rw [beq_iff_eq, Scan.byte_eq]
  have zero : (CPU.widen b == 0) = true ↔ b = 0 := cmp 0
  have quote : (CPU.widen b == 39) = true ↔ b = 39 := cmp 39
  have colon : (CPU.widen b == 58) = true ↔ b = 58 := cmp 58
  simp only [Test.select, Test.Case.holds, boundaryTests, zero, quote, colon]
  by_cases z : b = 0
  · simp [z]
  by_cases q : b = 39
  · simp [q]
  simp [z, q]

theorem boundary_select {xs : Code} (ok : Store.CodeOK xs) (dest fallback : Int64) :
    Test.select fallback (CPU.widen (head xs)) (boundaryTests dest) =
    if (splitArgs xs).1 = [] then dest else fallback := by
  rw [testBoundary]
  simp only [split_empty ok]

variable {m : CPU.State} {s : Spec.State} {p : Spec.Cursor} {stop gas : Nat}

theorem argument {pc dst : Int64} {xs : Code} {k : Keyword} (drop : DropOne pc dst)
    (h : Status s p stop m) (cur : Cursor stop (.keyword k :: xs) m) (enough : 1260000 + extra p ≤ gas) :
    ∃ g t, 1246000 + extra p ≤ g ∧ exec gas pc m = exec g dst t ∧
      Status s p stop t ∧ Cursor stop (spaces xs) t := by
  have le : size xs ≤ 2295 := Nat.le_trans (size_le (List.suffix_cons _ _)) cur.bound
  have used : leading (packed xs) ≤ size xs := leading_le _
  obtain ⟨u, rfl⟩ : ∃ u, gas = u+4+leading (packed xs)*6+1 :=
    ⟨gas-(5+leading (packed xs)*6), by omega⟩
  obtain ⟨t, run, fr, out⟩ := drop.run cur rfl u
  exact ⟨u, t, by omega, run, h.keep fr, out⟩

private theorem isolated {k : Keyword} {st : Statement} {pc fail dst : Int64}
    (syntaxError : Correction) (plain : k ≠ .rem ∧ k ≠ .data)
    (spec : ∀ args, command k args = standalone st args)
    (drop : DropOne (keywordPC k) pc)
    (test : Test.Chain .X1 fail pc (boundaryTests dst))
    (error : ∀ gas s, exec (gas+1) fail s = exec gas 10872 s)
    (success : ∀ {s p stop gas m} (rest : Code), Status s p stop m → 1245000 ≤ gas →
      Sim (Spec.executeStatement .terminal s {p with body := rest} st) (exec gas dst m)) :
    Handle (.keyword k) := by
  intro s p stop gas m xs h start _ cur enough
  obtain ⟨g, t, lo, run, h', next⟩ := argument drop h cur enough
  obtain ⟨u, rfl⟩ := splitGas g 6
  obtain ⟨v, a, left, checked, fr, _⟩ := next.tests test u
  rw [boundary_select next.ok] at checked
  have step : exec (u+6) pc t = _ := checked
  rw [Spec.execute, parse_command start plain, spec, tokenPC, run, step, standalone]
  by_cases empty : (splitArgs (spaces xs)).1 = []
  · rw [ite_eq_left empty, empty]
    exact success _ (h'.keep fr) (by omega)
  · rw [ite_eq_right empty, ite_eq_right (by simpa using empty)]
    obtain ⟨j, rfl⟩ := splitGas v 1
    rw [error]
    exact syntaxError (h'.keep fr) (by omega)

theorem eraseProgram (h : Active s loc m) (enough : 1857 ≤ gas) :
    Sim (Spec.prompt .terminal {s with work := {}}) (exec gas 7180 m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1857
  let a := ((m.put .X11 1024).put .X9 0).put .X30 7192
  have fr : Frame m a [.X11, .X9, .X30] := by unfold a; keep_registers
  obtain ⟨t, run, saved, keep⟩ := Store.erased (s := a) (n := 0) (ls := []) (by decide)
    (by simp [a, get_put]) (by simp [a, get_put, Store.start, Store.records]) bytesAt.nil (k+31)
  have active : Active {s with work := {}} loc t := by
    refine ⟨Store.Valid.initial, saved, ?_, h.width, ?_, ?_, ?_⟩
    · rw [keep _ (by decide)]; simp [a, get_put, Store.start, Store.records]
    · exact (keep _ (by decide)).trans ((fr.reg _ (by decide)).trans h.column)
    · exact (keep _ (by decide)).trans ((fr.reg _ (by decide)).trans h.direct)
    · intro n eq
      obtain ⟨le, val⟩ := h.location n eq
      exact ⟨le, (keep _ (by decide)).trans ((fr.reg _ (by decide)).trans val)⟩
  rw [show CPU.returnPC a .X30 = 7192 by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]; rfl] at run
  have code : exec (k+1857) 7180 m = exec (k+30) 12020 t :=
    (more (at7180 _)).trans ((more (at7184 _)).trans
      ((more (at7188 _)).trans (run.trans (more (at7192 _)))))
  rw [code]
  exact prompt active (by omega)

theorem exitSystem (m : CPU.State) (gas : Nat) :
    Sim Spec.close (exec (gas+2) 5216 m) := by
  have step (s : CPU.State) : atInstruction 12124 s =
      .ok (.close, located (CPU.returnPC s .X30) s) := by
    rw [fetch 12124 (by decide)]; rfl
  have close := step (m.put .X30 5220)
  rw [more (at5216 _), exec, segment, advance]
  unfold located at *
  unfold atInstruction at close
  rw [close]
  exact .close

theorem finishCommand (correction : Correction) : Handle (.keyword .finish) := by
  refine isolated (st := .finish) (pc := 5076) (fail := 5100) (dst := 12020) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (at5100 s)) ?_
  · drop_one 5048 to 5076
  · test_chain 5076 to 5100
  · intro s p stop gas m rest h enough
    exact prompt h.active (by omega)

theorem stopCommand (correction : Correction) : Handle (.keyword .stop) := by
  refine isolated (st := .stop) (pc := 5132) (fail := 5156) (dst := 11792) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (at5156 s)) ?_
  · drop_one 5104 to 5132
  · test_chain 5132 to 5156
  · intro s p stop gas m rest h enough
    exact report (d := .stopped) h.active (.inl (by decide)) (by omega)

theorem systemCommand (correction : Correction) : Handle (.keyword .system) := by
  refine isolated (st := .system) (pc := 5188) (fail := 5212) (dst := 5216) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (at5212 s)) ?_
  · drop_one 5160 to 5188
  · test_chain 5188 to 5212
  · intro s p stop gas m rest h enough
    obtain ⟨k, rfl⟩ := splitGas gas 2
    exact exitSystem m k

theorem newCommand (correction : Correction) : Handle (.keyword .new) := by
  refine isolated (st := .new) (pc := 7152) (fail := 7176) (dst := 7180) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (at7176 s)) ?_
  · drop_one 7124 to 7152
  · test_chain 7152 to 7176
  · intro s p stop gas m rest h enough
    exact eraseProgram h.active (by omega)

theorem invalidFunction (correction : Correction) {k : Keyword}
    (conv : k = .cint ∨ k = .csng ∨ k = .cdbl) : Handle (.keyword k) := by
  intro s p stop gas m xs h start _ _ enough
  rcases conv with rfl | rfl | rfl <;>
    rw [Spec.execute, parse_command start (by decide)] <;> exact correction h (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
