import GWBasic.Proofs.Interactive.Loop.Prepared
import GWBasic.Proofs.Interactive.Loop.Seek

namespace GWBasic.Proofs.Interactive.Entry.Flow.Loop

open GWBasic.Core GWBasic.AArch64
open Spec (Value NumericType Counter Header)
open Packed Arithmetic
open Stack (base Parameters)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {c : Counter} {i : Nat}
  {j : Fin 26} {kind : NumericType} {fs : List Spec.Frame} {hdr : Header} {start : Value}
  {exit : Spec.Cursor}

verify_pc L.initCounter .. L.initCounter_32

private theorem loadStart (params : Parameters c m i j kind)
    (ptr : m.get .X8 = .ofNat 64 i) (fit : i+24 < 65536)
    (stored : At m 880 start) (typed : start.kind = kind) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+57+5) pc%L.initCounter m = exec g pc%L.initCounter_20 t ∧
      Frame m t (.X15 :: scalarRegs) ∧ Holds t start := by
  let a := (((m.put .X0 (.ofNat 64 (i+1))).put .X27 (.ofNat 64 (i+1))).put .X15
    (width kind)).put .X19 880
  have fa : Frame m a [.X0,.X27,.X15,.X19] := by unfold a; keep_registers
  obtain ⟨g,t,left,step,ft,out⟩ := read (v := start) (m := a) (i := 880)
    (by simp [a,get_put]) (by simp [a,get_put,typed]) (stored.same fa.mem)
    (by have := Packed.size_le start.kind; omega) pc%L.initCounter_20 gas
  have one : m.get .X8+1 = .ofNat 64 (i+1) := by rw [ptr,BitVec.ofNat_add]; rfl
  have w : CPU.widen (bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  refine ⟨g,t,left,?_,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩
  execute_pc L.initCounter .. L.initCounter_16
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,read_put,
    small_mask (by omega : i+1 < 65536),(bytesAt.cons.mp params.width).1,w]
  exact step

def enter (s : Spec.State) (c : Counter) (start : Value) :=
  let t := update {s with stack := .loop c :: s.stack} c start
  if Spec.pastLimit start c.bound c.stride then Spec.iterate .terminal t c.exit
  else Spec.advance .terminal t c.resume

private theorem firstTest (h : Status s c.exit stop m)
    (cur : Cursor stop (arguments c.exit.body) m) (src : Reach (arguments c.exit.body))
    (stack : s.stack = .loop c :: fs) (params : Parameters c m (base fs.length) j kind)
    (pos : m.get .X2 = .ofNat 64 (slot j kind)) (ptr : m.get .X8 = .ofNat 64 (base fs.length))
    (code : m.get .X15 = width kind) (value : counterValue s c = start) (lo : 1450000 ≤ gas) :
    Sim (if Spec.pastLimit start c.bound c.stride then Spec.iterate .terminal s c.exit
      else Spec.advance .terminal s c.resume) (exec gas pc%L.initCounter_28 m) := by
  have fit := topRoom h.active stack
  obtain ⟨l,rfl⟩ := splitGas gas 2
  let a := m.put .X6 63997
  have fa : Frame m a [.X6] := Frame.refl.put (by decide)
  obtain ⟨g,t,left,run,ft⟩ := test (s := s) (initial := true) (h.keep fa).active.stored
    (keepParams params fa) ((fa.reg _ (by decide)).trans pos)
    ((fa.reg _ (by decide)).trans code) ((fa.reg _ (by decide)).trans ptr)
    (by omega) (by simp [Phase,a,get_put]) (by omega : 1449000+172 ≤ l)
  rw [value] at run
  have ht := (h.keep fa).keep ft
  have address := (ft.reg _ (by decide)).trans ((fa.reg _ (by decide)).trans ptr)
  execute_pc L.initCounter_28 .. L.initCounter_32
  rw [run,resultPC]
  by_cases past : Spec.pastLimit start c.bound c.stride = true
  · rw [ite_eq_left past,ite_eq_left past,ite_eq_left rfl,Spec.iterate,stack,Spec.iterate.loop]
    rw [ite_eq_right (by simp)]
    have slots : fs.length+1 ≤ 10 := by
      have := ht.active.frames.fits
      rw [stack] at this
      exact this
    exact runIncrement ht ((cur.keep fa).keep ft) stack (keepParams (keepParams params fa) ft)
      ((ft.reg _ (by decide)).trans ((fa.reg _ (by decide)).trans pos)) address
      (success (seek fs) src c.exit c) (by unfold cost; omega)
      (by unfold cost Expression.reserve; split <;> omega)
  rw [ite_eq_right past,ite_eq_right past]
  exact resume ht.active (saved ht.active stack) address (by omega) (by omega)

theorem initCounter (a : Prepared s p hdr m j kind)
    (h : Status {s with stack := .loop (counter hdr p exit) :: s.stack} exit stop m)
    (cur : Cursor stop (arguments exit.body) m) (src : Reach (arguments exit.body))
    (lo : 1450200 ≤ gas) :
    Sim (enter s (counter hdr p exit) hdr.start) (exec gas pc%L.initCounter m) := by
  let c := counter hdr p exit
  have params := a.data.params p exit
  have fit := room a.room
  obtain ⟨l,rfl⟩ : ∃ l, gas = l+57+5 := ⟨gas-62,by omega⟩
  obtain ⟨g,b,left,first,fb,val⟩ := loadStart params a.ptr (by omega) a.data.first a.data.typed l
  obtain ⟨k,rfl⟩ := splitGas g 2
  obtain ⟨q,rfl⟩ := splitGas k 80
  let u := b.put .X19 (b.get .X2)
  have fu : Frame b u [.X19] := Frame.refl.put (by decide)
  have pos := (fb.reg _ (by decide)).trans a.dest
  obtain ⟨r,t,low,write,ht,ct,pt,dest,ptr,code⟩ :=
    storeCounter ((h.keep fb).keep fu) ((cur.keep fb).keep fu)
      (keepParams (keepParams params fb) fu) fit (by simp [u,get_put,pos])
      (val.frame fu) a.data.typed pc%L.initCounter_28 q
  change exec _ _ (u.put .X30 pc%L.initCounter_28) = _ at write
  rw [first,more (step%L.initCounter_20 _),more (step%L.initCounter_24 _),write]
  exact firstTest (c := c) ht ct src rfl pt (dest.trans ((fu.reg _ (by decide)).trans pos))
    (ptr.trans ((fu.reg _ (by decide)).trans ((fb.reg _ (by decide)).trans a.ptr)))
    code (readUpdate _ _ _) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Loop
