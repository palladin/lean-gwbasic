import GWBasic.Proofs.Interactive.Control.Split

/-! END, NEW, STOP and SYSTEM have the same grammar. They may be
followed by a comment or colon, but never by an argument. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Keyword Statement spaces)
open Spec.Parser (command standalone)

verify_pc L.end .. L.exitSystem
verify_pc L.new .. L.eraseProgram_12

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
    (h : Status s p stop m) (cur : Cursor stop (.keyword k :: xs) m) (enough : 2260000 + extra p ≤ gas) :
    ∃ g t, 2246000 + extra p ≤ g ∧ exec gas pc m = exec g dst t ∧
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
    (error : ∀ gas s, exec (gas+1) fail s = exec gas pc%L.syntax s)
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
    Sim (Spec.prompt .terminal {s with work := {}}) (exec gas pc%L.eraseProgram m) := by
  obtain ⟨k, rfl⟩ := splitGas gas 1857
  let a := ((m.put .X11 1024).put .X9 0).put .X30 pc%L.eraseProgram_12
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
  rw [show CPU.returnPC a .X30 = pc%L.eraseProgram_12 by unfold CPU.returnPC a; rw [get_put, ite_eq_left rfl]; rfl] at run
  have code : exec (k+1857) pc%L.eraseProgram m = exec (k+30) pc%L.ok t :=
    (more (step%L.eraseProgram _)).trans ((more (step%L.eraseProgram_4 _)).trans
      ((more (step%L.eraseProgram_8 _)).trans (run.trans (more (step%L.eraseProgram_12 _)))))
  rw [code]
  exact prompt active (by omega)

theorem exitSystem (m : CPU.State) (gas : Nat) :
    Sim Spec.close (exec (gas+2) pc%L.exitSystem m) := by
  have step (s : CPU.State) : atInstruction pc%L.device_close s =
      .ok (.close, located (CPU.returnPC s .X30) s) := by
    rw [fetch pc%L.device_close (by decide)]; rfl
  have close := step (m.put .X30 pc%L.edit)
  rw [more (step%L.exitSystem _), exec, segment, advance]
  unfold located at *
  unfold atInstruction at close
  rw [close]
  exact .close

theorem finishCommand (correction : Correction) : Handle (.keyword .finish) := by
  refine isolated (st := .finish) (pc := pc%L.endArgument) (fail := pc%L.endArgument_24) (dst := pc%L.ok) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (step%L.endArgument_24 s)) ?_
  · drop_one L.end to L.endArgument
  · test_chain L.endArgument to L.endArgument_24
  · intro s p stop gas m rest h enough
    exact prompt h.active (by omega)

theorem stopCommand (correction : Correction) : Handle (.keyword .stop) := by
  refine isolated (st := .stop) (pc := pc%L.stopArgument) (fail := pc%L.stopArgument_24) (dst := pc%L.break) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (step%L.stopArgument_24 s)) ?_
  · drop_one L.stop to L.stopArgument
  · test_chain L.stopArgument to L.stopArgument_24
  · intro s p stop gas m rest h enough
    exact report (d := .stopped) h.active (.inl (by decide)) (by omega)

theorem systemCommand (correction : Correction) : Handle (.keyword .system) := by
  refine isolated (st := .system) (pc := pc%L.systemArgument) (fail := pc%L.systemArgument_24) (dst := pc%L.exitSystem) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (step%L.systemArgument_24 s)) ?_
  · drop_one L.system to L.systemArgument
  · test_chain L.systemArgument to L.systemArgument_24
  · intro s p stop gas m rest h enough
    obtain ⟨k, rfl⟩ := splitGas gas 2
    exact exitSystem m k

theorem newCommand (correction : Correction) : Handle (.keyword .new) := by
  refine isolated (st := .new) (pc := pc%L.newArgument) (fail := pc%L.newArgument_24) (dst := pc%L.eraseProgram) correction
    (by decide) (fun _ => rfl) ?_ ?_ (fun _ s => more (step%L.newArgument_24 s)) ?_
  · drop_one L.new to L.newArgument
  · test_chain L.newArgument to L.newArgument_24
  · intro s p stop gas m rest h enough
    exact eraseProgram h.active (by omega)

theorem invalidFunction (correction : Correction) {k : Keyword}
    (conv : k = .cint ∨ k = .csng ∨ k = .cdbl) : Handle (.keyword k) := by
  intro s p stop gas m xs h start _ _ enough
  rcases conv with rfl | rfl | rfl <;>
    rw [Spec.execute, parse_command start (by decide)] <;> exact correction h (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow
