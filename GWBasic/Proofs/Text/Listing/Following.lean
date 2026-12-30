import GWBasic.Proofs.Text.Listing.Poll
import GWBasic.Proofs.Text.Silent

/-! The writer leaves X4 at the byte after the zero terminator.
LIST can now advance X10 and, if present, load the next header. -/

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first before after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Spec.Environment} {pc pc' : Int64}
  {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row} {r : Row} {P : Invariant}

variable {loc : Option Nat} {last : Nat}

open Interactive.Entry (compared_ge get_compared map_output)

open Interactive.Entry (read_put)

verify_text L.listEol_12 .. L.listEol_48

private theorem header {a : CPU.State} (line : RecordAt pre r a)
    (pos : a.get .X10 = .ofNat 64 (address pre)) (gas : Nat) :
    ∃ t, exec (gas+7) textpc%L.listEol_24 a = exec gas textpc%L.listNext t ∧
    Frame a t Begin.headerRegs ∧ t.get .X5 = .ofNat 64 r.number := by
  have fits := line.fits
  have mem := line.bytes
  rw [record,List.append_assoc,bytesAt.append] at mem
  have buf : bytesAt a (address pre) [r.number.toUInt8, (r.number >>> 8).toUInt8] := mem.1
  obtain ⟨lo,hi⟩ := bytesAt.cons.mp buf
  have high := (bytesAt.cons.mp hi).1
  have idx : a.get .X10 = .ofNat 64 (address pre) := pos
  have next : BitVec.ofNat 64 (address pre) + 1 = .ofNat 64 (address pre+1) := by
    rw [BitVec.ofNat_add (address pre) 1];rfl
  have small := line.small
  rw [more (textstep%L.listEol_24 _), more (textstep%L.listEol_28 _),
    more (textstep%L.listEol_32 _), more (textstep%L.listEol_36 _),
    more (textstep%L.listEol_40 _), more (textstep%L.listEol_44 _), more (textstep%L.listEol_48 _)]
  refine ⟨_,rfl,?_,?_⟩
  · exact (((((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put
      (by decide)).put (by decide)).put (by decide)
  · simp only [get_put,read_put,idx,ite_true,show XReg.X20 ≠ .X5 by decide,
      show XReg.X27 ≠ .X5 by decide,show XReg.X27 ≠ .X10 by decide,
      show XReg.X5 ≠ .X10 by decide,show XReg.X27 ≠ .X20 by decide,
      ite_false,small_mask (show address pre < 65536 by omega),lo,next,
      small_mask (show address pre+1 < 65536 by omega),high,Interactive.Entry.Store.header (by omega : r.number ≤ 65535)]

private theorem reach {cost : Nat} {rs : List XReg}
    (h : Live w env shadow pc s m) (fr : Frame s t rs)
    (path : exec cost pc s = exec 0 pc' t) (left : Nat)
    (curr : XReg.X9 ∉ rs := by decide) (last : XReg.X11 ∉ rs := by decide) :
    ∃ b, Live w env shadow pc' t b ∧
      Console.cycle .terminal (left+cost) (.running none m) = Console.cycle .terminal left (.running none b) := by
  obtain ⟨b,rep,kept,same⟩ := Block.silent h.here.rep path left
  exact ⟨b,h.move fr rep kept curr last,same⟩

private theorem advance (live : Live w env shadow textpc%L.listEol_12 s m)
    (p : Position w shadow pre post) (pos : s.get .X4 = .ofNat 64 (address pre)) (k : Nat) :
    ∃ a b, Frame s a [.X10] ∧ a.get .X10 = .ofNat 64 (address pre) ∧
      Live w env shadow (if (records (post.map Row.encoded)).length = 0 then textpc%L.ok else textpc%L.listEol_24) a b ∧
      Console.cycle .terminal (k+3) (.running none m) = Console.cycle .terminal k (.running none b) := by
  let v := s.put .X10 (s.get .X4)
  let a := compared v .X10 (v.get .X11)
  have fr : Frame s a [.X10] := (Frame.refl.put (by decide)).cmp
  have pos' : v.get .X10 = .ofNat 64 (address pre) := by simp [v,get_put,pos]
  obtain ⟨lim,fits,_⟩ := live.suffix p
  have cmp : (v.get .X11 ≤ v.get .X10) ↔ (records (post.map Row.encoded)).length = 0 := by
    rw [show v.get .X11 = s.get .X11 by simp [v,get_put],lim,pos',
      Interactive.Entry.Store.ofNat_ge (by omega) (by omega)]
    omega
  let dst : Int64 := if (records (post.map Row.encoded)).length = 0 then textpc%L.ok else textpc%L.listEol_24
  have path (g : Nat) : exec (g+3) textpc%L.listEol_12 s = exec g dst a := by
    refine (more (textstep%L.listEol_12 s)).trans ?_
    change exec (g+2) textpc%L.listEol_16 v = _
    rw [more (textstep%L.listEol_16 _),BitVec.shiftLeft_zero,more (textstep%L.listEol_20 _),compared_ge]
    simp only [decide_eq_true_eq,cmp];rfl
  obtain ⟨b,reached,same⟩ := reach live fr (path 0) k
  exact ⟨a,b,fr,pos',reached,same⟩

theorem following {env : Runtime} (live : Live w env shadow textpc%L.listEol_12 s m)
    (p : Position w shadow pre post) (pos : s.get .X4 = .ofNat 64 (address pre))
    (site : LocationAt s loc) (column : s.get .X13 = .ofNat 64 env.column)
    (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last)
    (pending : Spec.Pending) (budget : 52 ≤ gas) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.listLines .terminal (env.state w pending) loc (rows post last)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 3
  obtain ⟨a,b,fr,pos',reached,same⟩ := advance live p pos k
  have location := site.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))
  have col := (fr.reg _ (by decide)).trans column
  rw [same]
  cases post with
  | nil =>
    rw [ite_eq_left (show (records (List.map Row.encoded [])).length = 0 from rfl)] at reached
    have empty : rows [] last = [] := rfl
    rw [empty]
    exact (promptAt env reached col (normal location).1 (gas := k) (by omega)).matches
  | cons r post =>
    have ne : (records ((r::post).map Row.encoded)).length ≠ 0 := by
      rw [show records ((r::post).map Row.encoded) =
        record r.encoded ++ records (post.map Row.encoded) from rfl,
        List.length_append,Interactive.Entry.Store.Extended.record_length]
      omega
    rw [ite_eq_right ne] at reached
    have line := reached.recordAt p
    have pos : a.get .X10 = .ofNat 64 (address pre) := pos'
    have read := header line pos 0
    obtain ⟨t,path,keep,num⟩ := read
    obtain ⟨j,rfl⟩ := splitGas k 7
    obtain ⟨u,ready,run⟩ := reach reached keep path j
    rw [run]
    have firstVal : t.get .X5 = .ofNat 64 (first ((r::post).map Row.encoded)) := num
    exact next ready p ((keep.reg _ (by decide)).trans pos) firstVal
      (location.keep (keep.reg _ (by decide)) (keep.reg _ (by decide)))
      ((keep.reg _ (by decide)).trans col) bound
      ((keep.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans hi)) pending (by omega)

end GWBasic.Proofs.Text.Control.Listing
