import GWBasic.Proofs.Text.Statement.Read

/-! The two DATA loops share the same byte fetch. Only the unquoted
loop checks for a statement separator. -/

namespace GWBasic.Proofs.Text.Statement.Data

open Core AArch64 Interactive
open Interactive.Entry

verify_text L.data .. L.dataString_28

def region : Block.Region where
  cut pc := pc == textpc%L.endLine || pc == textpc%L.afterStatement

noncomputable def exec := Block.exec region

theorem more {gas pc dst s t}
    (h : Block.atInstruction pc s = .ok (.internal, located dst t))
    (inside : (region.cut pc || pc == ImageIndex.pollPC) = false := by decide +kernel) :
    exec (gas+1) pc s = exec gas dst t :=
  Block.more h inside (fun _ impossible => False.elim impossible)

def loop (q : Bool) : Int64 := if q then textpc%L.dataString else textpc%L.data
def check (q : Bool) : Int64 := if q then textpc%L.dataString_12 else textpc%L.data_12

def next (q : Bool) (b : UInt8) : Int64 :=
  if b = 0 then textpc%L.endLine
  else if !q && b == 58 then textpc%L.afterStatement
  else loop (if b = 34 then !q else q)

theorem read (q : Bool) (gas : Nat) (s : CPU.State) :
    exec (gas+3) (loop q) s = exec gas (check q) (fetchNext s) := by
  cases q with
  | false =>
    have step : Reads region textpc%L.data textpc%L.data_12 := by
      change ∀ g s, exec (g+3) textpc%L.data s = exec g textpc%L.data_12 (fetchNext s)
      read_steps more (textstep%L.data) (textstep%L.data_4) (textstep%L.data_8)
    exact step gas s
  | true =>
    have step : Reads region textpc%L.dataString textpc%L.dataString_12 := by
      change ∀ g s, exec (g+3) textpc%L.dataString s = exec g textpc%L.dataString_12 (fetchNext s)
      read_steps more (textstep%L.dataString) (textstep%L.dataString_4) (textstep%L.dataString_8)
    exact step gas s

private def plain : List Test.Case :=
  [⟨.eq,0,textpc%L.endLine⟩,⟨.eq,58,textpc%L.afterStatement⟩,⟨.ne,34,textpc%L.data⟩]

private def quoted : List Test.Case :=
  [⟨.eq,0,textpc%L.endLine⟩,⟨.ne,34,textpc%L.dataString⟩]

private theorem atField : Test.Checks exec .X1 textpc%L.dataString textpc%L.data_12 plain := by
  text_chain L.data_12 to L.dataString

private theorem atString : Test.Checks exec .X1 textpc%L.dataString_28 textpc%L.dataString_12 quoted := by
  text_chain L.dataString_12 to L.dataString_28

theorem step {stop b bs s} (q : Bool) (cur : Cursor stop (b::bs) s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t Changes ∧ Cursor stop bs t ∧
      exec (gas+9) (loop q) s = exec g (next q (bs.headD 0)) t := by
  have move := read q (gas+6) s
  have tail := cur.next
  cases q with
  | false =>
    have select : ∀ b : UInt8, Test.select textpc%L.dataString (CPU.widen b) plain =
        next false b := by decide +kernel
    obtain ⟨g,t,lo,fr,path⟩ := atField.runSegment (fetchNext s) gas
    rw [tail.head,select] at path
    exact ⟨g,t,lo,(fetch_frame s).trans (fr.weaken (by simp)),tail.keep fr,move.trans path⟩
  | true =>
    have select : ∀ b : UInt8, Test.select textpc%L.dataString_28 (CPU.widen b) quoted =
        if b = 34 then textpc%L.dataString_28 else next true b := by decide +kernel
    obtain ⟨g,t,lo,fr,path⟩ := atString.runSegment (fetchNext s) (gas+2)
    rw [tail.head,select] at path
    have saved := (fetch_frame s).trans (fr.weaken (by simp))
    by_cases close : bs.headD 0 = 34
    · rw [ite_eq_left close] at path
      obtain ⟨k,rfl⟩ := splitGas g 1
      rw [close]
      exact ⟨k,t,by omega,saved,tail.keep fr,move.trans (path.trans (more (textstep%L.dataString_28 t)))⟩
    · rw [ite_eq_right close] at path
      exact ⟨g,t,by omega,saved,tail.keep fr,move.trans path⟩

end GWBasic.Proofs.Text.Statement.Data
