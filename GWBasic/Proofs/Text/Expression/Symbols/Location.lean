import GWBasic.Proofs.Text.Expression.Symbols.Close

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Live SourceAt Correction)
open Interactive.Entry (Frame get_put splitGas compared compared_eq get_compared)
open Interactive.Entry.Flow (packed head)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment)
open Spec (Code Symbol)
open Spec.Session (perform)
open Temps (skipCost)
open Spec.Expression (indices)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {d e : MachineData}
  {gas n a i j p last fuel : Nat} {P : Invariant} {r : Fragment} {xs ys zs : Code} {c : Char}
  {cs ds : List Char} {b : UInt8} {letter : Fin 26} {st : Stack} {pending : Spec.Pending}
  {k : Success} {rs : List XReg} {sym : Symbol} {ret : Int64} {dim : Bool}
  {ctx : Context st dst ret} {ptr : Nat} {done : Action.Done (List Nat × Code)}

/-! Save the first index, branch on the comma and evaluate a second index only if present. -/

verify_text L.indexedName .. L.indexedName_4
verify_text L.indexedName_12 .. L.indexedName_28
verify_text L.indexedName_36 .. L.indexedName_36

theorem second (repair : Correction P) (sub : Parse P fuel)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (used : Consumed zs xs) (bound : i ≤ 32767)
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [i]) n xs textpc%L.indexedName_12 s m)
    (depth : 4*(args xs).length+2 ≤ fuel) (enough : budget st xs + 475006 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (comma w fuel i (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨l,rfl⟩ := splitGas gas 3
  let t := compared (s.put .X7 1) .X1 44
  have fr : Frame s t [.X7] := (Frame.refl.put (by decide)).cmp
  have test : (!t.equal) = true ↔ head xs ≠ 44 := by
    have ch : s.get .X1 = CPU.widen (head xs) := h.cursor.head
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,ch,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (show CPU.widen (head xs) = CPU.widen 44 ↔ head xs = 44 from Entry.Scan.byte_eq)
  have path : Path 3 textpc%L.indexedName_12 s
      (if !t.equal then textpc%L.nameClosing else textpc%L.indexedName_24) t :=
    steps% L.indexedName_12 .. L.indexedName_20 from s
  obtain ⟨g,b,le,hb,kb,eb⟩ := h.machine.walk path l
  have top := h.move fr hb kb
  rw [eb]
  by_cases ok : head xs = 44
  case neg =>
    rw [ite_eq_left (test.mpr ok)] at top
    have no : ¬∃ ts, args xs = .char ',' :: ts := mt (h.input.toTail.toTokens.begins 44).mpr ok
    rw [one no]
    exact finish repair pending done (by simp) (by simp [Indices,bound]) used top
      (by simp [t,get_compared,get_put]) (by omega) cont
  rw [ite_eq_right (mt test.mp (not_not_intro ok))] at top
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.input.toTail.toTokens ok
  obtain ⟨input,sep,start⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input sep
  have shorter := sep.shorter
  obtain ⟨q,rfl⟩ := splitGas g (skipCost ts)
  obtain ⟨a,d,_,_,ready,step⟩ := Calls.advance top (by decide)
    (next:=textpc%L.indexedName_28) (textstep%L.indexedName_24 _) q
  rw [step,start,two h.input.toTail.toTokens.tail input]
  apply Calls.indexArgument repair sub pending _ ready (Calls.room h.room sep)
    (next:=textpc%L.indexedName_32) (textstep%L.indexedName_28 _)
    (by have := h.depth;omega) (by omega) (by rw [ctx.credit];omega)
  intro env' ys n' s' m' j g' consumed parsed value small left
  rw [ctx.credit] at left
  obtain ⟨k,rfl⟩ := splitGas g' 2
  obtain ⟨z,hz,ez⟩ := secondIndex parsed value (k+1)
  obtain ⟨u,hu,ku,eu⟩ := hz.machine.step (textstep%L.indexedName_36 _) k
  have last' := hz.move (Frame.refl.put (rs:=[.X7]) (by decide)) hu ku
  rw [ez,eu]
  exact finish repair pending done (by simp) (by simp [Indices,bound,small]) ((used.trans sep).trans consumed)
    last' (by rw [get_put,ite_eq_left rfl];rfl) (by omega) cont

/-! The complete one- and two-dimensional subscript parser, including nested expressions. -/

theorem indexed (repair : Correction P) (sub : Parse P fuel)
    (pending : Spec.Pending) (done : Action.Done (List Nat × Code))
    (used : Consumed zs (.char '(' :: xs))
    (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym [])
      n (.char '(' :: xs) textpc%L.indexedName s m)
    (depth : 4*(args (.char '(' :: xs)).length ≤ fuel+1)
    (enough : budget st (.char '(' :: xs) + 475000 ≤ gas)
    (cont : Result P w shadow r loc lines last ctx ptr dim sym zs pending done) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (indices w (fuel+1) (args xs)) done)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨input,paren,_⟩ := h.input.punct (by decide)
  have pay := Calls.price st h.input paren
  have shorter := paren.shorter
  obtain ⟨q,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨a,d,_,_,ready,step⟩ := Calls.advance h (by decide)
    (next:=textpc%L.indexedName_4) (textstep%L.indexedName _) q
  rw [step,first h.input.toTail.toTokens.tail input]
  apply Calls.indexArgument repair sub pending _ ready (Calls.room h.room paren)
    (next:=textpc%L.indexedName_8) (textstep%L.indexedName_4 _)
    (by have := h.depth;omega) (by omega) (by rw [ctx.credit];omega)
  intro env' ys n' s' m' i g consumed parsed value small left
  rw [ctx.credit] at left
  obtain ⟨l,rfl⟩ := splitGas g 1
  obtain ⟨z,hz,ez⟩ := firstIndex parsed value l
  rw [ez]
  exact second repair sub pending done ((used.trans paren).trans consumed) small hz
    (by have := consumed.shorter;omega) (by omega) cont

/-! Only an unsubscripted single-letter number occupies a fixed scalar slot. -/

verify_text L.skipNameSpace_8 .. L.skipNameSpace_36

theorem bracket (h : Top w env shadow r loc lines last target st n xs textpc%L.skipNameSpace_8 s m)
    (gas : Nat) :
    ∃ t u, Frame s t [.X7] ∧ Top w env shadow r loc lines last target st n xs
      (if head xs = 40 then textpc%L.indexedName else textpc%L.skipNameSpace_20) t u ∧
      t.get .X7 = 0 ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared (s.put .X7 0) .X1 40
  have fr : Frame s t [.X7] := (Frame.refl.put (by decide)).cmp
  have value : s.get .X1 = CPU.widen (head xs) := h.cursor.head
  have test : t.equal = true ↔ head xs = 40 := by
    simp only [t,compared_eq,get_put,reduceCtorEq,ite_false,value,beq_iff_eq]
    exact (show CPU.widen (head xs) = CPU.widen 40 ↔ head xs = 40 from Entry.Scan.byte_eq)
  obtain ⟨b,hb,kb,eb⟩ := h.machine.step (textstep%L.skipNameSpace_8 _) (gas+2)
  obtain ⟨d,hd,kd,ed⟩ := hb.step (textstep%L.skipNameSpace_12 _) (gas+1)
  obtain ⟨u,hu,ku,eu⟩ := hd.step (textstep%L.skipNameSpace_16 t) gas
  simp only [test] at hu
  exact ⟨t,u,fr,h.move fr hu (kb.trans (kd.trans ku)),by simp [t,get_compared,get_put],
    eb.trans (ed.trans eu)⟩

def scalarPC (s : Symbol) (dim : Bool) : Int64 :=
  if dim then textpc%L.syntax
  else if (s.scalar []).isSome then textpc%L.skipNameSpace_40 else textpc%L.selectName

theorem scalarTest (s : Symbol) :
    (s.scalar []).isSome = true ↔ s.name.length = 1 ∧ s.kind.isSome = true := by
  rw [←String.length_toList]
  unfold Symbol.scalar
  cases s.name.toList with
  | nil => simp
  | cons c cs =>
    cases cs <;> cases s.kind <;> simp [guard]

theorem scalarGate (mode : s.get .X3 = flag dim)
    (width : s.get .X15 = tag sym.kind) (len : s.get .X20 = .ofNat 64 sym.name.length)
    (fit : sym.name.length ≤ 40) :
    ∃ t, Frame s t [] ∧ Path 5 textpc%L.skipNameSpace_20 s (scalarPC sym dim) t := by
  have base := Path.step (textstep%L.skipNameSpace_20 s)
  unfold scalarPC
  cases dim
  case true =>
    rw [ite_eq_left (by rw [mode];decide)] at base
    exact ⟨_,.refl,base.extend (by decide)⟩
  rw [ite_eq_right (by rw [mode];decide)] at base
  have p := extendStep (extendStep base (textstep%L.skipNameSpace_24 _)) (textstep%L.skipNameSpace_28 _)
  have short : s.get .X20 = 1 ↔ sym.name.length = 1 := by
    rw [len,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  simp only [Bool.false_eq_true,ite_false,scalarTest]
  by_cases small : sym.name.length = 1
  case neg =>
    rw [ite_eq_right (by simp [small])]
    rw [ite_eq_left (by simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,
      short,small,not_false_eq_true])] at p
    exact ⟨_,Frame.refl.cmp,p.extend (by decide)⟩
  rw [ite_eq_right (by simp only [compared_eq,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,
    short,small,not_true_eq_false,not_false_eq_true])] at p
  have q := extendStep (extendStep p (textstep%L.skipNameSpace_32 _)) (textstep%L.skipNameSpace_36 _)
  simp only [compared_eq,get_compared,width,small,true_and] at q ⊢
  generalize sym.kind = k at q ⊢
  cases k with
  | none => exact ⟨_,Frame.refl.cmp.cmp,q⟩
  | some ty => cases ty <;> exact ⟨_,Frame.refl.cmp.cmp,q⟩

/-! A nested call may change variables. The name used by its caller is still in the original line. -/

def location (r : Fragment) (last ptr : Nat) (sym : Symbol) : Prop :=
  ∃ pre post, Statement.code r.origin = pre ++ Variables.chars sym.name ++ post ∧
    ptr + (Variables.chars sym.name).length + post.length = last

structure Label (r : Fragment) (last ptr : Nat) (sym : Symbol) : Prop where
  address : location r last ptr sym
  small : 0 < sym.name.length ∧ sym.name.length ≤ 40
  chars : ∀ ch ∈ sym.name.toList, ch.toNat ≤ 126
  first : ∃ i : Fin 26, ∃ ds, sym.name.toList = initial i :: ds

theorem label (input : Input r (source letter cs xs)) (id : Name r letter cs xs)
    (fit : (packed (source letter cs xs)).length ≤ last) :
    Label r last (start last letter cs xs) (symbol env letter cs xs) :=
  by
    obtain ⟨len,le,letters⟩ := id.legal
    refine ⟨?_,⟨len,le⟩,letters,⟨letter,(cs.take 39),?_⟩⟩
    · obtain ⟨pre,e⟩ := input.suffix.trans r.suffix
      let tail := bytes ((spelling letter cs).drop 40) ++ packed xs
      refine ⟨packed pre,tail,?_,?_⟩
      · change packed r.origin.encoded.body = _
        rw [←e,packed,List.flatMap_append,List.append_assoc]
        have eq := packedText (spelling letter cs) xs
        rw [show (source letter cs xs).flatMap tokenBytes = _ from eq]
        simp only [Variables.chars,symbol,name,String.toList_ofList,tail,bytes,←List.append_assoc,
          ←List.map_append,List.take_append_drop]
      · change last - (packed (source letter cs xs)).length + _ + _ = last
        rw [packedText,List.length_append,List.length_map] at fit ⊢
        simp only [symbol,name,Variables.chars,String.toList_ofList,List.length_take,bytes,
          tail,List.length_append,List.length_map,List.length_drop]
        omega
    · simp [symbol,name,spelling]

theorem original (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    ∃ a, bytesAt s a (Statement.code r.origin) ∧ 1024 ≤ a ∧
      a + (Statement.code r.origin).length = last ∧ last < 63600 := by
  cases src with
  | direct buf =>
    refine ⟨61440,(bytesAt.append.mp buf).1,by decide,rfl,?_⟩
    have := Statement.code_bound r.origin
    unfold Fragment.stop;omega
  | @stored pre post pos =>
    have row := live.recordAt pos
    have buf := (bytesAt.append.mp (bytesAt.append.mp row.bytes).1).2
    have fits := row.fits
    rw [Entry.Store.Extended.record_length] at fits
    have lower : 1024 ≤ Control.address pre := Nat.le_add_right _ _
    exact ⟨Control.address pre + 2,buf,by omega,rfl,by unfold Control.stop;omega⟩

theorem Label.read (id : Label r last ptr sym) (src : SourceAt w shadow r s loc lines last)
    (live : Live w env shadow pc s m p) :
    bytesAt s ptr (Variables.chars sym.name) ∧ 1024 ≤ ptr ∧ ptr + sym.name.length ≤ last ∧ last < 63600 := by
  obtain ⟨a,buf,lo,eq,hi⟩ := original src live
  obtain ⟨pre,post,body,pos⟩ := id.address
  rw [body,List.length_append,List.length_append] at eq
  rw [body] at buf
  have chars := (bytesAt.append.mp (bytesAt.append.mp buf).1).2
  rw [show a+pre.length = ptr by omega] at chars
  have : (Variables.chars sym.name).length = sym.name.length := by simp [Variables.chars,String.length_toList]
  exact ⟨chars,by omega,by omega,hi⟩

end GWBasic.Proofs.Text.Expression.Symbols
