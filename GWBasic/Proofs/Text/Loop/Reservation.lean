import GWBasic.Proofs.Text.Loop.Increment
import GWBasic.Proofs.Interactive.Loop.Prepared
import GWBasic.Proofs.Text.Frames.Push

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt)
open Entry (Frame get_put splitGas)
open Entry.Flow (packed)
open Entry.Flow.Stack (base Parameters)
open Statement (Cursor Fragment)
open Control.Reference (keep)
open Control.Path (exec reach)
open Spec (Code Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64} {r : Fragment}
  {xs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8} {fs : List Spec.Frame} {c : Counter}
  {P : Invariant}

/-! Reload the saved start only after the entire FOR header and its NEXT have been checked. -/

section
open Entry.Packed (Holds width)
open Entry.Flow.Loop (scalarRegs add)
open Expression (Path)

variable {v : Value} {j : Nat}

verify_text L.initCounter .. L.initCounter_32

theorem loadStart (params : Parameters c s j i kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 ≤ 496)
    (stored : bytesAt s 880 (valueBytes (storageValue v))) (typed : v.kind = kind) :
    ∃ t, Path 64 textpc%L.initCounter s textpc%L.initCounter_20 t ∧
      Frame s t (.X15 :: scalarRegs) ∧ Holds t v := by
  let a := (((s.put .X0 (.ofNat 64 (j+1))).put .X27 (.ofNat 64 (j+1))).put .X15
    (width kind)).put .X19 880
  have fa : Frame s a [.X0,.X27,.X15,.X19] := by unfold a;keep_registers
  obtain ⟨t,path,ft,out⟩ := read (v:=v) (s:=a) (j:=880)
    (by simp [a,get_put]) (by simp [a,get_put,typed]) (stored.same fa.mem)
    (by have := Entry.Packed.size_le v.kind;omega) textpc%L.initCounter_20
  have one : s.get .X8+1 = .ofNat 64 (j+1) := by rw [ptr,BitVec.ofNat_add];rfl
  have w : CPU.widen (Entry.Packed.bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  have first := steps% L.initCounter .. L.initCounter_16 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,Entry.read_put,
    small_mask (by omega : j+1 < 65536),(bytesAt.cons.mp params.width).1,w] at first
  exact ⟨t,first.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩

end

/-! An initially exhausted FOR executes its matching NEXT. Otherwise the saved cursor resumes the body. -/

section
open Entry.Packed (width)
open Entry.Flow.Loop (keepParams add testRegs arguments)
open Entry.Flow.Loop.TestBranch (Phase)
open Entry.Flow.Assignment (name)

variable {v value : Value} {initial : Bool} {pending : Spec.Pending} {body : Code}

theorem firstTest (pending : Spec.Pending)
    (h : Active w env shadow loc lines textpc%L.initCounter_28 s m)
    (stack : env.stack = .loop c::fs) (exit : c.exit = ⟨loc,body,lines⟩)
    (src : SourceAt w shadow r s loc lines stop) (tail : After r xs (arguments body))
    (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (fmt : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length)) (value : w.vars.read c.name = v)
    (enough : cost fs + 80200 ≤ gas) :
    Matches (Related P) (lift env (if Spec.pastLimit v c.bound c.stride then
        Spec.iterate .terminal (env.state w pending) c.exit
      else Spec.advance .terminal (env.state w pending) c.resume))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  let a := s.put .X6 63997
  have fa : Frame s a [.X6] := Frame.refl.put (by decide)
  have st : Stored shadow a := Entry.transfer h.stored fa.mem (fa.reg _ (by decide))
    (by rw [fa.reg _ (by decide),←program_size];exact h.limit)
  obtain ⟨t,path,ft⟩ := readBack st h.saved.cells (keepParams params fa) value
    ((fa.reg _ (by decide)).trans dest) ((fa.reg _ (by decide)).trans fmt)
    ((fa.reg _ (by decide)).trans ptr) room (initial:=true) (by simp [Phase,a,get_put])
  have f : Frame s t (.X6::testRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨n,lim,run⟩ := (steps% L.initCounter_28 .. L.initCounter_32 from s).add path
  obtain ⟨k,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,same⟩ := reach h f (run 0) k
  have addr := (f.reg .X8 (by decide)).trans ptr
  rw [same]
  cases done : Spec.pastLimit v c.bound c.stride <;> rw [done] at last
  · rw [ite_eq_right (by decide)]
    exact Control.Stack.resumeSaved last (counter last stack).2.1 addr (by omega) pending
      (by unfold cost at enough;omega)
  rw [ite_eq_left rfl,exit,Spec.iterate,show (env.state w pending).stack = .loop c::fs from stack,
    Spec.iterate.loop,ite_eq_right (by simp [exit])]
  exact increment (search (matched increment) fs) pending body (arguments body) last stack
    (src.keep f) tail (keep cur f) addr ((f.reg _ (by decide)).trans dest)
    (keepParams params f) (by omega)

end

/-! The first assignment updates both the scalar bank and the spec before testing the loop bounds. -/

section
open Entry.Flow.Loop (keepParams scalarRegs parametersWrite arguments)
open Entry.Flow.Assignment (name)
open Assignment (bank)

variable {v value : Value} {j : Nat} {pending : Spec.Pending} {body : Code}

theorem initCounter (pending : Spec.Pending)
    (h : Active w env shadow loc lines textpc%L.initCounter s m)
    (stack : env.stack = .loop c::fs) (exit : c.exit = ⟨loc,body,lines⟩)
    (src : SourceAt w shadow r s loc lines stop) (tail : After r xs (arguments body))
    (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (start : bytesAt s 880 (valueBytes (storageValue v))) (typed : v.kind = kind)
    (enough : cost fs + 80400 ≤ gas) :
    Matches (Related P) (lift env (let st := Spec.store (env.state w pending) c.name v
      if Spec.pastLimit v c.bound c.stride then Spec.iterate .terminal st c.exit
      else Spec.advance .terminal st c.resume))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  obtain ⟨a,⟨n,lim,path⟩,fa,val⟩ := loadStart params ptr room start typed
  obtain ⟨j,rfl⟩ := splitGas gas (0+n)
  obtain ⟨b,atA,eq⟩ := reach h fa (path 0) j
  have conv : outcome (v.coerceTo kind) = some v := by rw [←typed];cases v <;> rfl
  have pos := (fa.reg _ (by decide : XReg.X2 ∉ .X15::scalarRegs)).trans dest
  obtain ⟨k,rfl⟩ := splitGas j 82
  obtain ⟨g,t,u,low,change,last,run⟩ := Scalar.store atA val conv pos (dst:=textpc%L.initCounter_28)
    (textstep%L.initCounter_20 _) (textstep%L.initCounter_24 _) k
  have next := cursor change (src.keep fa) atA tail.suffix (keep cur fa)
  have value : (bank w i kind v).vars.read c.name = v := by
    rw [show c.name = name i kind from params.name];simp [bank,Spec.Values.write,Spec.Values.read]
  have store : Spec.store (env.state w pending) c.name v = env.state (bank w i kind v) pending := by
    rw [Spec.store,show c.name = name i kind from params.name];rfl
  rw [eq,run,store]
  exact firstTest pending last stack exit (change.source (src.keep fa)) tail next
    (parametersWrite (keepParams params fa) room change.write typed)
    ((change.write.reg _ (by decide)).trans pos)
    (by rw [change.write.reg _ (by decide),val.width_eq,typed])
    (by rw [change.write.reg _ (by decide),fa.reg _ (by decide),ptr]) value (by omega)

end

/-! During a FOR search one slot is reserved. Its exit address becomes valid only when a matching NEXT is found. -/

open Entry.Flow.Loop (Data room)
open Spec (Header)

variable {p : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}

structure HeaderAt (w shadow : Spec.Workspace) (env : Runtime) (p : Spec.Cursor) (hdr : Header)
    (s : CPU.State) (i : Fin 26) (kind : NumericType) : Prop where
  room : env.stack.length < Spec.frameLimit
  ptr : s.get .X8 = .ofNat 64 (base env.stack.length)
  dest : s.get .X2 = .ofNat 64 (slot i kind)
  data : Data hdr s (base env.stack.length) i kind
  saved : Frames.Saved w shadow p s (base env.stack.length)

theorem HeaderAt.keep (h : HeaderAt w shadow env p hdr s i kind) (fr : Frame s t rs)
    (ptr : XReg.X8 ∉ rs := by decide) (dst : XReg.X2 ∉ rs := by decide) :
    HeaderAt w shadow env p hdr t i kind :=
  ⟨h.room,(fr.reg _ ptr).trans h.ptr,(fr.reg _ dst).trans h.dest,
    h.data.transfer (fun mem _ => mem.same fr.mem),
    Frames.Keep.saved (fun buf _ => buf.same fr.mem) h.saved (Nat.le_add_right _ _)⟩

structure Searching (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (loc : Option Nat) (lines : List Spec.Line) (pc : Int64) (s : CPU.State) (m : MachineState) :
    Prop extends Live w env shadow pc s m where
  origin : Control.Origin w shadow s loc lines
  column : s.get .X13 = .ofNat 64 env.column
  frames : Frames.Represents w shadow env.stack s 1

theorem Searching.reach {cost : Nat} (h : Searching w env shadow loc lines pc s m)
    (fr : Frame s t rs) (path : exec cost pc s = exec 0 dst t) (left : Nat)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (address : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide) :
    ∃ b, Searching w env shadow loc lines dst t b ∧
      Console.cycle .terminal (left+cost) (.running none m) = Console.cycle .terminal left (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.here.rep path left
  exact ⟨b,⟨h.toLive.move fr rep kept curr last,
    h.origin.keep (fr.reg _ mode) (fr.reg _ number) (fr.reg _ address),
    (fr.reg _ column).trans h.column,h.frames.same fr.mem⟩,same⟩

theorem Searching.location (h : Searching w env shadow loc lines pc s m) : Control.LocationAt s loc := by
  cases h.origin with
  | direct zero => exact .direct zero
  | stored pos _ one value => exact .stored one value (h.toLive.recordAt pos).small

theorem Searching.syntaxError (h : Searching w env shadow loc lines textpc%L.syntax s m)
    (pending : Spec.Pending) (enough : 2000000 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) loc .syntaxError))
      (Console.cycle .terminal gas (.running none m)) := by
  cases h.origin with
  | direct zero =>
    exact Control.signal_syntax.reportAt (d:=.syntaxError) (env.state w pending) (.inr rfl)
      h.toLive (.direct zero) env.bound h.column (by omega) zero
  | stored pos _ mode cur =>
    exact Control.Repair.correction (env.state w pending) h.toLive pos mode cur env.bound h.column enough

end GWBasic.Proofs.Text.Loop
