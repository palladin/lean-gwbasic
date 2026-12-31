import GWBasic.Proofs.Text.NumericInput.Buffer

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Entry.Flow (packed size head)
open Spec (Code Token Value NumericType Variable)
open Record (unpack)
open Core
open Entry (Frame get_put compared_eq leading)
open Entry.Flow.Input (passId passKeep Field pairRegs)
open Statement (Cursor Fragment Rest)
open Control.Reference (keep)
open Expression (Path Input rest)
open Control.Path (more)
open Kraken.AArch64 (XReg)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf

variable {xs ys zs : Code} {x : Token} {v : Value} {s t u : CPU.State} {b : UInt8} {last k : Nat}
  {dst next : Int64} {field : Field} {r : Fragment} {i : Fin 26} {kind : NumericType}
  {tail ds : Code} {names : List Variable} {stop : Nat} {w : Spec.Workspace} {reg : XReg}

/-! X3 walks the names and X4 the reply. The two register swaps let both readers use X4. X2 keeps the chosen variable address while the value is decoded. -/

verify_text L.inputField .. L.inputField_36

private theorem targetName (h : PairAt last stop xs ys s) (src : Names r xs tail names) :
    ∃ k t ds i kind rest, k + 5*size ds ≤ 34 + 5*size xs ∧
      Path k textpc%L.inputField s textpc%L.inputField_20 t ∧
      Frame s t pairRegs ∧ Cursor last (packed ds) t ∧ Buffer last ds t ∧ size ds < size xs ∧
      names = name i kind :: rest ∧ Remaining r tail ds rest ∧
      t.get .X19 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (positionOf stop ys) := by
  let a := ((s.put .X0 (s.get .X4)).put .X4 (s.get .X3)).put .X3 (s.get .X4)
  have fa : Frame s a [.X0,.X4,.X3] := by unfold a;keep_registers
  have swap : Path 3 textpc%L.inputField s textpc%L.inputField_12 a := by
    have path := steps% L.inputField .. L.inputField_8 from s
    simp only [get_put,ite_true,reduceCtorEq,ite_false] at path
    exact path
  obtain ⟨b,step,fb,cur⟩ := skip (dst:=textpc%L.inputField_16) src.tokens
    ((h.program.same fa.mem).ptr (by simp [a,get_put,h.target])) (textstep%L.inputField_12 a)
  obtain ⟨k,t,ds,i,kind,le,ft,ptr,read,addr,_,run⟩ := Scalar.read (dst:=textpc%L.inputField_20)
    src.input cur src.letter (textstep%L.inputField_16 _)
  have len := src.tokens.length
  have lt := read.used.bytes
  obtain ⟨rest,eq,r⟩ := src.restOf read
  have fr : Frame s t pairRegs := ((fa.weaken (by decide)).trans
    (fb.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨_,t,ds,i,kind,rest,?_,(swap.add step).add (Path.ofZero run),fr,ptr,
    ⟨ptr.fits,by have := h.program.lo;omega,ptr.data⟩,by omega,eq,r,addr,?_⟩
  · omega
  rw [ft.reg _ (by decide),fb.reg _ (by decide)]
  simp [a,get_put,h.field]

theorem pair (h : PairAt last stop xs ys s) (src : Names r xs tail names) (pass : passId s) :
    ∃ k t ds i kind rest, k + 5*size ds ≤ 44 + 5*size xs ∧
      Path k textpc%L.inputField s textpc%L.inputField_40 t ∧
      Frame s t pairRegs ∧ Buffer last ds t ∧ size ds < size xs ∧
      names = name i kind :: rest ∧ Remaining r tail ds rest ∧
      t.get .X2 = .ofNat 64 (slot i kind) ∧ t.get .X3 = .ofNat 64 (positionOf last ds) ∧
      Reading (476 + cost ys) stop textpc%L.inputField_40 t (Spec.field (unpack ys)) := by
  obtain ⟨k,b,ds,i,kind,rest,le,path,fb,ptr,buf,lt,eq,r,addr,pos⟩ := targetName h src
  let a := (((b.put .X2 (b.get .X19)).put .X0 (b.get .X4)).put .X4 (b.get .X3)).put .X3 (b.get .X4)
  have fa : Frame b a [.X2,.X0,.X4,.X3] := by unfold a;keep_registers
  have swap : Path 4 textpc%L.inputField_20 b textpc%L.inputField_36 a := by
    have run := steps% L.inputField_20 .. L.inputField_32 from b
    simp only [get_put,ite_true,reduceCtorEq,ite_false] at run
    exact run
  obtain ⟨t,run,ft,atField⟩ := skip (dst:=textpc%L.inputField_40) h.source.tokens
    ((h.data.same (fa.mem.trans fb.mem)).ptr (by simp [a,get_put,pos])) (textstep%L.inputField_36 a)
  rw [h.source.skip] at atField
  rw [h.source.leading] at run
  have fr := (fb.trans (fa.weaken (by decide))).trans (ft.weaken (by decide))
  refine ⟨_,t,ds,i,kind,rest,?_,(path.add swap).add run,fr,buf.same (ft.mem.trans fa.mem),
    lt,eq,r,?_,?_,readField h.source atField (passKeep pass fr)⟩
  · omega
  · rw [ft.reg _ (by decide)];simp [a,get_put,addr]
  · rw [ft.reg _ (by decide)];simp only [a,get_put,ite_true,ptr.ptr];rfl

/-! The last target requires the end of the reply. Every other target requires a comma in both buffers before advancing both pointers. -/

section
open Entry (read_put)
open Entry.Flow.Input (endRegs)

verify_text L.fieldEnd .. L.inputDone_8

private theorem targetTest (buf : Buffer last xs s) (pos : s.get .X3 = .ofNat 64 (positionOf last xs)) :
    ∃ t, Path 4 textpc%L.fieldEnd s
      (if head xs = 44 then textpc%L.fieldEnd_16 else textpc%L.lastField) t ∧ Frame s t [.X0,.X27] := by
  have eq : CPU.widen (head xs) = 44 ↔ head xs = 44 := Entry.Scan.byte_eq (b:=head xs) (v:=44)
  have fit : positionOf last xs < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) buf.fits
  have path := steps% L.fieldEnd .. L.fieldEnd_12 from s
  simp only [get_put,ite_true,read_put,pos,small_mask fit,buf.read,compared_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  refine ⟨_,path,?_⟩
  keep_registers

theorem lastField (buf : Buffer last xs s) (pos : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (edge : Rest r xs tail) :
    ∃ t, Path 6 textpc%L.fieldEnd s
      (if unpack ys = [] then textpc%L.lastField_8 else textpc%L.redoInput) t ∧ Frame s t [.X0,.X27] := by
  have ne : head xs ≠ 44 := by
    rcases edge.boundary with rfl|⟨zs,rfl⟩|⟨zs,rfl⟩ <;> exact fun e => nomatch e
  obtain ⟨a,step,fr⟩ := targetTest buf pos
  rw [ite_eq_right ne] at step
  have eq : a.get .X1 = 0 ↔ unpack ys = [] := by
    rw [fr.reg _ (by decide),cur.head]
    exact (Entry.Scan.byte_eq (b:=head ys) (v:=0)).trans
      ((h.tokens.symbol 0).symm.trans (Entry.Flow.head_zero h.tokens.ascii))
  have path := steps% L.lastField .. L.lastField_4 from a
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  exact ⟨_,step.add path,fr.cmp⟩

theorem commaTest (buf : Buffer last (.char ','::xs) s)
    (pos : s.get .X3 = .ofNat 64 (positionOf last (.char ','::xs))) (cur : Cursor stop (packed ys) s) :
    ∃ t, Path 6 textpc%L.fieldEnd s
      (if head ys = 44 then textpc%L.fieldEnd_24 else textpc%L.redoInput) t ∧ Frame s t [.X0,.X27] := by
  obtain ⟨a,step,fr⟩ := targetTest buf pos
  rw [Entry.Flow.head_cons,ite_eq_left (by decide)] at step
  have eq : a.get .X1 = 44 ↔ head ys = 44 := by
    rw [fr.reg _ (by decide),cur.head]
    exact Entry.Scan.byte_eq (b:=head ys) (v:=44)
  have path := steps% L.fieldEnd_16 .. L.fieldEnd_20 from a
  simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,eq,ite_not] at path
  exact ⟨_,step.add path,fr.cmp⟩

theorem commas (buf : Buffer last (.char ',' :: xs) s)
    (pos : s.get .X3 = .ofNat 64 (positionOf last (.char ',' :: xs)))
    (h : Normalized (.char ','::ys)) (cur : Cursor stop (packed (.char ','::ys)) s) (hi : 63240 ≤ stop) :
    ∃ t, Path 9 textpc%L.fieldEnd s textpc%L.inputField t ∧ Frame s t endRegs ∧ PairAt last stop xs ys t := by
  obtain ⟨a,step,fr⟩ := commaTest buf pos cur
  rw [Entry.Flow.head_cons,ite_eq_left (by decide)] at step
  obtain ⟨targets,advance⟩ := buf.drop
  obtain ⟨data,addr⟩ := (h.buffer cur hi).drop
  have path := steps% L.fieldEnd_24 .. L.fieldEnd_32 from a
  simp only [get_put,reduceCtorEq,ite_false] at path
  have f : Frame s ((a.put .X3 (a.get .X3+1)).put .X4 (a.get .X4+1)) endRegs :=
    ((fr.weaken (by decide)).put (by decide)).put (by decide)
  refine ⟨_,step.add path,f,targets.same f.mem,?_,data.same f.mem,?_,hi,h.punct (by decide)⟩
  · rw [get_put,ite_eq_right (by decide),get_put,ite_eq_left rfl,
      fr.reg _ (by decide),pos,←advance,BitVec.ofNat_add];rfl
  · rw [get_put,ite_eq_left rfl,fr.reg _ (by decide),cur.ptr,←addr,BitVec.ofNat_add];rfl

end

/-! The validation pass runs without writes. Even an invalid final field leaves every variable and the saved request unchanged. -/

open Entry.Flow.Input (lastSpec moreSpec missing)

verify_text L.inputValue .. L.inputValue_8

def exitPC (names : List Variable) (ys : Code) : Int64 :=
  if (Spec.fields names (unpack ys)).isSome then textpc%L.lastField_8 else textpc%L.redoInput

private theorem skipWrite (mode : s.get .X6 = 63995) :
    ∃ t, Path 3 textpc%L.inputValue s textpc%L.fieldEnd t ∧ Frame s t [.X0] := by
  have path := steps% L.inputValue .. L.inputValue_8 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    mode,beq_self_eq_true] at path
  exact ⟨_,path,(Frame.refl.put (by decide)).cmp⟩

theorem noComma (src : Normalized ys) (bad : head ys ≠ 44) :
    ¬ ∃ zs, unpack ys = .char ',' :: zs :=
  mt (Entry.Flow.head_char (b:=44) src.tokens.ascii (by decide) (by decide)).mpr
    (mt (src.tokens.symbol 44).mp bad)

theorem validateRow (atPair : PairAt last stop xs ys s) (src : Names r xs tail names)
    (mode : s.get .X6 = 63995) :
    ∃ t, Path (550*size xs + cost ys) textpc%L.inputField s (exitPC names ys) t ∧
      Frame s t pairRegs := by
  induction names generalizing xs ys s with
  | nil => exact False.elim (src.nonempty rfl)
  | cons x names ih =>
    obtain ⟨k,a,ds,i,kind,rest,le,path,fa,buf,lt,eq,r,_,ptr,read⟩ := pair atPair src (.inl mode)
    cases eq
    cases read with
    | bad step ft fail =>
      rw [exitPC,Entry.Flow.Input.invalid fail rfl]
      exact ⟨_,(path.add step).extend (by omega),fa.trans (ft.weaken (by decide))⟩
    | @done b value zs price left step fb ok source cur _ =>
      have f := fa.trans (fb.weaken (by decide))
      obtain ⟨t,skip,ft⟩ := skipWrite ((f.reg .X6 (by decide)).trans mode)
      have prefixPath := (path.add step).add skip
      have fr := f.trans (ft.weaken (by decide))
      have prog := buf.same (ft.mem.trans fb.mem)
      have addr := (ft.reg .X3 (by decide)).trans ((fb.reg _ (by decide)).trans ptr)
      have data := keep cur ft
      cases r with
      | last edge =>
        obtain ⟨u,last,fu⟩ := lastField prog addr source data edge
        rw [exitPC,lastSpec ok]
        split
        · rename_i e; rw [ite_eq_left e] at last
          exact ⟨u,(prefixPath.add last).extend (by omega),fr.trans (fu.weaken (by decide))⟩
        · rename_i e; rw [ite_eq_right e] at last
          exact ⟨u,(prefixPath.add last).extend (by omega),fr.trans (fu.weaken (by decide))⟩
      | @more ds _ h =>
        by_cases sep : head zs = 44
        · obtain ⟨zs,eq⟩ := Control.Path.symbol source.tokens sep
          change _ = Token.char ',' :: zs at eq
          cases eq
          obtain ⟨u,more,fu,next⟩ := commas prog addr source data atPair.high
          have all := fr.trans (fu.weaken (by decide))
          obtain ⟨w,run,fw⟩ := ih next h ((all.reg _ (by decide)).trans mode)
          have same : exitPC (name i kind :: names) ys = exitPC names zs := by
            change Spec.field (unpack ys) = some (value,.char ',' :: unpack zs) at ok
            simp [exitPC,moreSpec ok h.nonempty]
          rw [same]
          have := cost_tail (.char ',') zs
          have := Entry.Flow.size_le (List.suffix_cons (.char ',') ds)
          exact ⟨w,((prefixPath.add more).add run).extend (by omega),all.trans fw⟩
        obtain ⟨u,test,fu⟩ := commaTest prog addr data
        rw [ite_eq_right sep] at test
        rw [exitPC,missing ok h.nonempty (noComma source sep)]
        exact ⟨u,(prefixPath.add test).extend (by omega),fr.trans (fu.weaken (by decide))⟩

end GWBasic.Proofs.Text.NumericInput
