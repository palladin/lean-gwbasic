import GWBasic.Proofs.Text.NumericInput.Pass
import GWBasic.Proofs.Text.NumericInput.Conversion
import GWBasic.Proofs.Text.Scalar.Store
import GWBasic.Proofs.Text.Control.Failure
import GWBasic.Proofs.Text.Listing.Correction
import GWBasic.Proofs.Text.Frames.Token

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Entry.Flow (packed size head)
open Spec (Code Token Value NumericType Request Variable)
open Record (unpack)
open Core
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow.Input (Field pairRegs lastSpec moreSpec missing)
open Entry.Packed (Holds width)
open Statement (Cursor Fragment Rest)
open Control.Reference (keep)
open Expression (Path extendStep Input rest)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Control (Active SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs)

variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value} {s t u : CPU.State} {b : UInt8}
  {gas last n k : Nat} {pc dst next : Int64} {field : Field} {r : Fragment} {i : Fin 26}
  {kind : NumericType} {tail ds : Code} {names : List Variable} {req : Request} {stop : Nat}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u' : Kraken.AArch64.MachineState} {reg : XReg} {P : Invariant}
  {pairs : List (Variable × Value)} {input : Value} {budget : Nat}

/-! After a successful assignment both cursors remain live in the updated workspace. A later assignment may target the same variable again. -/

verify_text L.writeField .. L.writeField_4

def Continue (P : Invariant) (env : Runtime) (r : Fragment) (req : Request)
    (last stop budget : Nat) (xs ys : Code) (pairs : List (Variable × Value)) : Prop :=
  ∀ {w shadow s m gas}, SourceAt w shadow r s req.resume.line req.resume.following last →
    Active w env.reset shadow req.resume.line req.resume.following textpc%L.fieldEnd s m →
    Buffer last xs s → s.get .X3 = .ofNat 64 (positionOf last xs) →
    Cursor stop (packed ys) s → s.get .X6 = 63996 → budget ≤ gas →
    Matches (Related P) (lift env (Spec.receive.commit .terminal req (state env w req) pairs))
      (Console.cycle .terminal gas (.running none m))

theorem Buffer.updated (h : Buffer last xs s) (update : Scalar.Update s t i kind v) :
    Buffer last xs t := by
  have bound := h.lo
  have endAt := h.fits
  refine ⟨endAt,bound,update.preserve h.bytes ?_ ?_⟩
  · unfold positionOf;omega
  · rw [List.length_append,List.length_singleton]
    change positionOf last xs + (size xs + 1) ≤ 65536
    unfold positionOf;omega

theorem store (src : SourceAt w shadow r s req.resume.line req.resume.following last)
    (a : Active w env.reset shadow req.resume.line req.resume.following textpc%L.writeField s m)
    (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (hi : 63240 ≤ stop)
    (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (conv : outcome (input.coerceTo kind) = some v)
    (cont : Continue P env r req last stop budget xs ys pairs) (enough : budget+82 ≤ gas) :
    Matches (Related P) (lift env (Spec.receive.commit .terminal req
      (Spec.store (state env w req) (name i kind) v) pairs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,t,u,left,update,active,eq⟩ := Scalar.store (dst:=textpc%L.fieldEnd) a val conv dest
    (textstep%L.writeField _) (textstep%L.writeField_4 _) j
  have data := (h.buffer cur hi).updated update
  have next : Cursor stop (packed ys) t :=
    ⟨cur.fits,cur.size,data.bytes,(update.write.reg _ (by decide)).trans cur.ptr,
      (update.write.reg _ (by decide)).trans cur.head⟩
  rw [eq]
  exact cont (update.source src) active (buf.updated update) ((update.write.reg _ (by decide)).trans addr)
    next ((update.write.reg _ (by decide)).trans mode) (by omega)

/-! The second pass branches past the validation shortcut. X8 selects the target width while X2 still holds the destination address. -/

section
open Entry.Scan.Extended.Conversion

theorem widthPath (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) :
    ∃ t, Path 12 textpc%L.inputValue s textpc%L.inputValue_16 t ∧
      Frame s t [.X0,.X8,.X30] ∧ t.get .X8 = width kind := by
  have check := steps% L.inputValue .. L.inputValue_8 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode] at check
  rw [ite_eq_right (by decide)] at check
  let a := compared (s.put .X0 63995) .X6 63995
  have fa : Frame s a [.X0] := (Frame.refl.put (by decide)).cmp
  obtain ⟨t,path,ft,fmt⟩ := Scalar.widthCall (dst:=textpc%L.inputValue_16)
    ((fa.reg _ (by decide)).trans dest) (textstep%L.inputValue_12 _)
  exact ⟨t,check.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),fmt⟩

theorem overflowColumn (a : Active w env.reset shadow loc lines pc s m)
    (fr : Frame s t deliveryRegs) (zero : t.get .X13 = 0)
    (rep : Block.Represents (located dst t) u') (high : CPU.PreservesUpper m.data u'.data) :
    Active w env.reset shadow loc lines dst t u' :=
  ⟨a.toLive.move fr rep high,
    a.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
    zero,a.frames.same fr.mem⟩

end

/-! Evaluate the target conversion before writing a field. In the warning case the physical console writes exactly the bytes emitted by the specification before continuing. -/

section
open Entry.Scan.Extended (region)

theorem write (src : SourceAt w shadow r s req.resume.line req.resume.following last)
    (a : Active w env.reset shadow req.resume.line req.resume.following textpc%L.inputValue s m)
    (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (hi : 63240 ≤ stop)
    (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s input)
    (cont : Continue P env r req last stop budget xs ys pairs)
    (base : 2000000 ≤ budget) (enough : budget+497 ≤ gas) :
    Matches (Related P) (lift env (Spec.receive.commit .terminal req
      (state env w req) ((name i kind,input)::pairs))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨b,⟨k,le,step⟩,fb,fmt⟩ := widthPath mode dest
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨y,atB,eq⟩ := Control.Path.reach a fb (step 0) j
  obtain ⟨g,rfl⟩ := splitGas j 403
  obtain ⟨l,t,lo,out⟩ := inputSite.run (val.frame fb) fmt g
  have final : region.cut textpc%L.writeField = true := by decide +kernel
  rw [eq,Spec.receive.commit,Spec.evaluate,show (name i kind).kind = kind from rfl]
  generalize cv : input.coerceTo kind = result at out ⊢
  cases out with
  | ok ft held path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atB.here.rep (path.trans (Block.exit final l t))
    have active := atB.keep ft (atB.toLive.move ft rep kept)
    rw [same]
    exact store (input:=input) ((src.keep fb).keep ft) active (buf.same (ft.mem.trans fb.mem))
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),addr]) h (keep (keep cur fb) ft) hi
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),dest]) held (by rw [cv];rfl) cont (by omega)
  | error ft path =>
    have cut : region.cut textpc%L.overflow = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atB.here.rep (path.trans (Block.exit cut l t))
    have active := atB.keep ft (atB.toLive.move ft rep kept)
    rw [same]
    exact active.fail Control.Repair.correction .overflow (.answer req) (by omega)
  | warning ft column held path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) atB.here.rep path
    have active := overflowColumn (env:=env) atB ft column rep kept
    rw [same,Spec.Evaluation.deliver,Spec.emit,lift,Entry.map_output]
    apply Entry.output_match
    exact store (input:=input) ((src.keep fb).keep ft) active (buf.same (ft.mem.trans fb.mem))
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),addr]) h (keep (keep cur fb) ft) hi
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),dest]) held (by rw [cv];rfl) cont (by omega)

end

/-! After the last assignment the machine copies the program cursor back to X4. It rereads the delimiter and resumes the suspended statement. -/

private theorem resumePath (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs)) :
    ∃ t, Path 6 textpc%L.inputDone s textpc%L.afterStatement t ∧
      Frame s t nextRegs ∧ Cursor last (packed xs) t := by
  let a := (s.put .X4 (s.get .X3)).put .X30 textpc%L.inputDone_8
  have fa : Frame s a [.X4,.X30] := (Frame.refl.put (by decide)).put (by decide)
  have ptr : a.get .X4 = .ofNat 64 (positionOf last xs) := by simp [a,get_put,addr]
  have src := (buf.same fa.mem).ptr ptr
  obtain ⟨t,run,ft,cur⟩ := Control.Stack.token src.fits src.size src.data src.ptr
  rw [show CPU.returnPC a .X30 = textpc%L.inputDone_8 by simp [CPU.returnPC,a,get_put];rfl] at run
  have read : Path 3 textpc%L.readToken a textpc%L.inputDone_8 t := ⟨3,by decide,run⟩
  have path := (steps% L.inputDone .. L.inputDone_4 from s).add read
  exact ⟨t,extendStep path (textstep%L.inputDone_8 t),
    (fa.weaken (by decide)).trans (ft.weaken (by decide)),cur⟩

private theorem toDone (mode : s.get .X6 = 63996) :
    ∃ t, Path 3 textpc%L.lastField_8 s textpc%L.inputDone t ∧ Frame s t [.X0] := by
  have path := steps% L.lastField_8 .. L.lastField_16 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    mode,beq_self_eq_true] at path
  exact ⟨_,path,(Frame.refl.put (by decide)).cmp⟩

theorem complete (ok : CodeOK r.encoded.body) (edge : Rest r xs req.resume.body)
    (h : Normalized ys) (endAt : unpack ys = []) (base : 1400015 ≤ budget) :
    Continue P env r req last stop budget xs ys [] := by
  intro w shadow s m gas src a buf addr cur mode enough
  obtain ⟨b,step,fb⟩ := lastField buf addr h cur edge
  rw [ite_eq_left endAt] at step
  obtain ⟨c,path,fc⟩ := toDone ((fb.reg _ (by decide)).trans mode)
  have fr := fb.trans (fc.weaken (by decide))
  obtain ⟨t,run,ft,ptr⟩ := resumePath (buf.same fr.mem) ((fr.reg _ (by decide)).trans addr)
  have all : Frame s t pairRegs := (fr.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨k,le,exec⟩ := (step.add path).add run
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨u,last,eq⟩ := Control.Path.reach a all (exec 0) j
  rw [eq,Spec.receive.commit]
  exact (src.keep all).resume ok edge last ptr (.answer req) (by omega)

/-! Commit fields in order. The induction hypothesis runs on the updated workspace, including when a name occurs twice. An error stops at its own field. -/

theorem commit : Commit P := by
  intro w env shadow r req last stop xs ys names s m gas pairs atPair targets ok src active mode valid enough
  induction names generalizing w shadow xs ys s m gas pairs with
  | nil => exact False.elim (targets.nonempty rfl)
  | cons x names ih =>
    obtain ⟨k,a,ds,i,kind,rest,le,path,fa,buf,lt,eq,r',dest,ptr,read⟩ := pair atPair targets (.inr mode)
    cases eq
    cases read with
    | bad _ _ fail =>
      rw [Entry.Flow.Input.invalid fail rfl] at valid
      cases valid
    | @done b value zs price left step fb read source cur held =>
      have f := fa.trans (fb.weaken (by decide))
      obtain ⟨n,lim,run⟩ := path.add step
      obtain ⟨g,rfl⟩ := splitGas gas (0+n)
      obtain ⟨y,atValue,start⟩ := Control.Path.reach active f (run 0) g
      let budget := 5000000 + 3000*size ds + cost zs + 9
      have base : 2000000 ≤ budget := by unfold budget;omega
      have pay : budget+497 ≤ g := by unfold budget;omega
      have assign (ps : List (Variable × Value)) := write (P:=P) (env:=env) (req:=req)
        (pairs:=ps) (input:=value) (budget:=budget) (gas:=g) (src.keep f) atValue (buf.same fb.mem)
        ((fb.reg _ (by decide)).trans ptr) source cur atPair.high ((f.reg _ (by decide)).trans mode)
        ((fb.reg _ (by decide)).trans dest) held
      rw [start]
      cases r' with
      | last edge =>
        rw [lastSpec read] at valid
        split at valid
        · rename_i endAt
          cases valid
          exact assign [] (complete ok edge source endAt (by omega)) base pay
        cases valid
      | @more ds _ h =>
        by_cases sep : head zs = 44
        · obtain ⟨zs,eq⟩ := Control.Path.symbol source.tokens sep
          change _ = Token.char ',' :: zs at eq
          cases eq
          change Spec.field (unpack ys) = some (value,.char ',' :: unpack zs) at read
          rw [moreSpec read h.nonempty] at valid
          obtain ⟨ps,tail,rfl⟩ := Option.map_eq_some_iff.mp valid
          refine assign ps ?_ base pay
          intro w' shadow' t u fuel src' next prog addr data phase available
          obtain ⟨v,path,fr,pair⟩ := commas prog addr source data atPair.high
          obtain ⟨j,bound,steps⟩ := path
          obtain ⟨l,rfl⟩ := splitGas fuel (0+j)
          obtain ⟨z,atNext,go⟩ := Control.Path.reach next fr (steps 0) l
          rw [go]
          have := cost_tail (.char ',') zs
          have := Entry.Flow.size_le (List.suffix_cons (.char ',') ds)
          exact ih pair h (src'.keep fr) atNext ((fr.reg _ (by decide)).trans phase) tail
            (by unfold budget at available;omega)
        rw [missing read h.nonempty (noComma source sep)] at valid
        cases valid

end GWBasic.Proofs.Text.NumericInput
