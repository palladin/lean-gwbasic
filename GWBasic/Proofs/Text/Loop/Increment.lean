import GWBasic.Proofs.Text.Loop.Sum
import GWBasic.Proofs.Text.Scalar.Store
import GWBasic.Proofs.Text.Loop.Leave
import GWBasic.Proofs.Text.Frames.Return
import GWBasic.Proofs.Text.Scalar.Width
import GWBasic.Proofs.Text.Control.Failure

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry (Frame get_put compared compared_eq splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Stack (base Parameters)
open Statement (Cursor Fragment)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Spec (Code Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Packed (Holds width)
open Entry.Flow.Loop (keepParams parametersWrite ordinary add post testRegs update)
open Expression (Path extendStep)
open Entry.Scan.Extended (region)
open Entry.Flow.Loop.TestBranch (Phase resultPC)
open Entry.Flow.Assignment (name)
open Assignment (bank)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs ys : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {fs : List Spec.Frame} {c : Counter}
  {P : Invariant} {v value : Value} {j : Nat} {initial : Bool} {pending : Spec.Pending}

/-! After writing the increment, the machine reloads the top frame from the stack depth byte. Both the initial and later tests read the value just stored. -/

verify_text L.incremented_12 .. L.incremented_36

abbrev refreshRegs : List XReg := .X6 :: Control.Stack.topRegs

theorem refresh (frames : Frames.Represents w shadow (.loop c::fs) s) :
    ∃ t, Path 7 textpc%L.incremented_32 s textpc%L.loopTest t ∧ Frame s t refreshRegs ∧
      t.get .X8 = .ofNat 64 (base fs.length) ∧ Phase t false := by
  let a := s.put .X30 (textpc%L.incremented_36 : Int64).toUInt64.toBitVec
  have fa : Frame s a Control.Stack.topRegs := Frame.refl.put (by decide)
  obtain ⟨b,step,fb,ptr⟩ := Control.Stack.top (Control.Stack.sizeValue (frames.same fa.mem)) 0
  rw [show CPU.returnPC a .X30 = textpc%L.incremented_36 by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at step
  rw [List.length_cons,show 232+24*(fs.length+1) = base fs.length by unfold base;omega] at ptr
  have path := (Path.step (textstep%L.incremented_32 s)).add (Path.ofZero step)
  exact ⟨_,extendStep path (textstep%L.incremented_36 _),
    ((fa.trans fb).weaken (by decide)).put (by decide),by rw [get_put,ite_eq_right (by decide),ptr],
    by simp [Phase,get_put]⟩

theorem readBack (stored : Stored shadow s) (cells : w.vars = shadow.vars)
    (params : Parameters c s j i kind) (value : w.vars.read c.name = v)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (fmt : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 ≤ 496) (mode : Phase s initial) :
    ∃ t, Path 176 textpc%L.loopTest s (resultPC initial (Spec.pastLimit v c.bound c.stride)) t ∧
      Frame s t testRegs := by
  have info := scalar stored cells params
  rw [value] at info
  exact test params info.2 info.1 dest fmt ptr (by omega) mode

theorem cursor (change : Scalar.Update s t i kind v) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines pc s m) (suffix : List.IsSuffix xs r.encoded.body)
    (cur : Cursor stop (packed xs) s) : Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := Control.Stack.siteOf src
  have low := (Control.Stack.buffer (env:=env) h.toLive site suffix).1
  have := cur.fits
  have := cur.size
  exact ⟨cur.fits,cur.size,change.preserve cur.data (by omega)
    (by rw [List.length_append,List.length_singleton];omega),
    (change.write.reg _ (by decide)).trans cur.ptr,(change.write.reg _ (by decide)).trans cur.head⟩

/-! Store the incremented value before testing the limit. Resume the saved loop body or finish this variable and process the remainder of NEXT. -/

theorem finish (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines textpc%L.incremented_24 s m)
    (stack : env.stack = .loop c::fs) (src : SourceAt w shadow r s loc lines stop)
    (tail : After r xs ys) (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (held : Holds s v)
    (typed : v.kind = kind) (enough : cost fs + 8300 ≤ gas) :
    Matches (Related P) (lift env (post ⟨loc,body,lines⟩ ys c fs (env.state w pending) v))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  have conv : outcome (v.coerceTo kind) = some v := by rw [←typed];cases v <;> rfl
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,b,y,lo,change,atB,eq⟩ := Scalar.store h held conv dest (dst:=textpc%L.incremented_32)
    (textstep%L.incremented_24 _) (textstep%L.incremented_28 _) j
  have next := cursor change src h tail.suffix cur
  have site := change.source src
  have frames := atB.frames
  rw [stack] at frames
  obtain ⟨a,step,fa,ptr,mode⟩ := refresh frames
  have after := parametersWrite params room change.write typed
  have st : Stored (bank shadow i kind v) a := by
    have old := atB.stored
    exact ⟨old.capacity,(fa.reg _ (by decide)).trans old.current,by rw [fa.reg _ (by decide)];exact old.limit,
      old.listing.same fa.mem,old.idle.same fa.mem,old.typed,fun i k => (old.values i k).same fa.mem⟩
  have value : (bank w i kind v).vars.read c.name = v := by
    rw [show c.name = name i kind from params.name];simp [bank,Spec.Values.write,Spec.Values.read]
  obtain ⟨t,path,ft⟩ := readBack st atB.saved.cells (keepParams after fa) value
    ((fa.reg _ (by decide)).trans ((change.write.reg _ (by decide)).trans dest))
    (by rw [fa.reg _ (by decide),change.write.reg _ (by decide),held.width_eq,typed]) ptr room mode
  obtain ⟨n,lim,run⟩ := step.add path
  have f : Frame b t (.X6:: .X8::testRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨k,rfl⟩ := splitGas g (0+n)
  obtain ⟨u,last,same⟩ := reach atB f (run 0) k
  have addr := (ft.reg .X8 (by decide)).trans ptr
  have state : update (env.state w pending) c v = env.state (bank w i kind v) pending := by
    rw [update,Spec.store,show c.name = name i kind from params.name];rfl
  rw [eq,same,post,state]
  cases done : Spec.pastLimit v c.bound c.stride <;> rw [done] at last
  · rw [ite_eq_left (by decide),←stack]
    exact Control.Stack.resumeSaved last (counter last stack).2.1 addr (by omega) pending
      (by unfold cost at enough;omega)
  · rw [ite_eq_right (by decide)]
    exact exhausted ih pending body last stack (site.keep f) tail (keep next f) addr (by omega)

/-! The special return address 63999 means that addition has finished. Convert its result back to the counter's type, including integer overflow. -/

section
open Entry.Scan.Extended.Conversion (Calls exitPC callRegs Result)

private theorem calls : Calls textpc%L.incremented_16 textpc%L.incremented_20 textpc%L.incremented_24 :=
  ⟨fun _ _ => Entry.Scan.Extended.more (textstep%L.incremented_16 _),
   fun _ _ => Entry.Scan.Extended.more (textstep%L.incremented_20 _)⟩

abbrev convRegs : List XReg := .X8 :: callRegs

open Entry.Flow.Loop.TestBranch hiding more exec region in
theorem convert (mode : s.get .X6 = 63999) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s v) :
    ∃ t, Path 383 textpc%L.atomEnd s (exitPC (v.coerceTo kind) textpc%L.incremented_24) t ∧
      Frame s t convRegs ∧ Result t (v.coerceTo kind) := by
  obtain ⟨a,step,fa⟩ := special (.inr (.inr mode))
  let b := compared (a.put .X0 63999) .X6 ((a.put .X0 63999).get .X0)
  have fb : Frame s b [.X0] := (fa.put (by decide)).cmp
  have check := steps% L.incremented .. L.incremented_8 from a
  rw [ite_eq_right (by simp [compared_eq,get_put,fa.reg .X6 (by decide),mode,BitVec.shiftLeft_zero]),
    BitVec.shiftLeft_zero] at check
  obtain ⟨u,first,fu,code⟩ := Scalar.widthCall (dst:=textpc%L.incremented_16)
    ((fb.reg _ (by decide)).trans dest) (textstep%L.incremented_12 _)
  have before : Frame s u [.X0,.X30,.X8] := (fb.weaken (by decide)).trans (fu.weaken (by decide))
  obtain ⟨g,t,_,second,ft,answer⟩ := calls.run (val.frame before) code 0
  have path : Path 364 textpc%L.incremented_16 u (exitPC (v.coerceTo kind) textpc%L.incremented_24) t :=
    Path.segment second (by omega) (by cases v.coerceTo kind <;> simp only [exitPC] <;> decide +kernel)
  exact ⟨t,((step.add check).add first).add path,
    (before.weaken (by decide)).trans (ft.weaken (by decide)),answer⟩

theorem checked (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines textpc%L.atomEnd s m)
    (stack : env.stack = .loop c::fs) (src : SourceAt w shadow r s loc lines stop)
    (tail : After r xs ys) (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (mode : s.get .X6 = 63999) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (plain : v.coerceTo kind = .error .overflow ∨ ∃ z, v.coerceTo kind = .ok z)
    (enough : cost fs + 9000 ≤ gas) :
    Matches (Related P) (lift env (Spec.evaluate .terminal (env.state w pending) loc
      (v.coerceTo c.name.kind) (post ⟨loc,body,lines⟩ ys c fs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,⟨n,lim,path⟩,ft,res⟩ := convert mode dest val
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,eq⟩ := reach h ft (path 0) g
  rw [eq,show c.name.kind = kind by rw [params.name]]
  rcases plain with bad|⟨z,good⟩
  · rw [bad] at last ⊢
    exact Control.Active.fail Control.Repair.correction .overflow last pending
      (by unfold cost at enough;omega)
  rw [good] at res last ⊢
  rcases res with bad|actual
  · cases bad
  cases actual with
  | ordinary held _ =>
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [good];rfl)
    exact finish ih pending body last stack (src.keep ft) tail (keep cur ft)
      (keepParams params ft) ((ft.reg _ (by decide)).trans dest) held typed (by omega)

end

/-! Every NEXT matches, including nested searches and comma-separated lists. A floating-point carry prints the warning before the counter is tested. -/

theorem increment : Increment P := by
  intro fs ih w env shadow loc lines r stop xs s m gas c i kind pending body ys h stack src tail cur ptr dest params enough
  have room := (counter h stack).1
  obtain ⟨typed,buf⟩ := scalar h.stored h.saved.cells params
  obtain ⟨a,⟨j,lim,path⟩,fa,mode,result⟩ := prepare params buf typed dest ptr (by omega)
  obtain ⟨n,rfl⟩ := splitGas gas (0+j)
  obtain ⟨b,atA,first⟩ := reach h fa (path 0) n
  obtain ⟨k,rfl⟩ := splitGas n 1778
  specialize result k
  have plain := ordinary typed params.stepKind params.narrow
  have final : region.cut textpc%L.atomReady = true := by decide +kernel
  have site := src.keep fa
  have after := keep cur fa
  have key := keepParams params fa
  have addr := (fa.reg _ (by decide)).trans dest
  rw [first,add,Spec.applyOp,Value.combine]
  unfold Entry.Flow.Loop.counterValue
  dsimp only [Runtime.state]
  generalize Value.binary .plus (w.vars.read c.name) c.stride = sum at result plain ⊢
  cases result with
  | @ok g t v low ft val step =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atA.here.rep (step.trans (Block.exit final g t))
    have active := atA.keep ft (atA.toLive.move ft rep kept)
    rw [same]
    exact checked ih pending body active stack (site.keep ft) tail (keep after ft)
      (keepParams key ft) ((ft.reg _ (by decide)).trans mode)
      ((ft.reg _ (by decide)).trans addr) val plain (by omega)
  | @warning g t v low ft col val step =>
    unfold Spec.emit Entry.Scan.Extended.exec at step
    rw [Block.exit final g t] at step
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) atA.here.rep step
    have active : Active w env.reset shadow loc lines textpc%L.atomEnd t u :=
      ⟨atA.toLive.move ft rep kept,
        atA.origin.keep (ft.reg _ (by decide)) (ft.reg _ (by decide)) (ft.reg _ (by decide)),
        col,atA.frames.same ft.mem⟩
    rw [same]
    exact Entry.output_match "Overflow\r\n".toUTF8.data.toList <|
      checked ih pending body active stack (site.keep ft) tail (keep after ft)
        (keepParams key ft) ((ft.reg _ (by decide)).trans mode)
        ((ft.reg _ (by decide)).trans addr) val plain (by omega)

end GWBasic.Proofs.Text.Loop
