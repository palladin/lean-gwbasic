import GWBasic.Proofs.Text.Listing.Poll
import GWBasic.Proofs.Text.Prefix
import GWBasic.Proofs.Text.Silent

namespace GWBasic.Proofs.Text.Control.Listing

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (start first after records)
open Interactive.Entry (Frame located get_put compared splitGas)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace}

/-! LIST writes a real CR and LF after the last byte of each row. -/

section
open Interactive.Entry.Display (newlineRegs)

variable {env : Spec.Environment} {s t : CPU.State} {m u : MachineState} {gas : Nat}
  {loc : Option Nat}

verify_text L.listEol_8 .. L.listEol_8

private theorem crlf (site : LocationAt s loc) (gas : Nat) :
    ∃ t, Frame s t newlineRegs ∧ t.get .X13 = 0 ∧
      Interactive.Entry.Extended.Diagnostic.exec (gas+12) textpc%L.listEol s =
        output [13,10] (Interactive.Entry.Extended.Diagnostic.exec gas textpc%L.listEol_12 t) := by
  let a := (compared s .X24 3).put .X30 textpc%L.listEol_12
  obtain ⟨t,path,fr,zero⟩ := Interactive.Entry.Display.Extended.newline a gas
  have link : CPU.returnPC a .X30 = textpc%L.listEol_12 := by
    rw [CPU.returnPC]; unfold a; rw [get_put,ite_eq_left rfl];rfl
  rw [link] at path
  have start : Frame s a newlineRegs := Frame.refl.cmp.put (by decide)
  refine ⟨t,start.trans fr,zero,?_⟩
  have ne : ¬(s.get .X24 == 3) = true := by simpa using (normal site).2
  rw [Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol _),
    Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol_4 _),Interactive.Entry.compared_eq,
    ite_eq_right ne,Interactive.Entry.Extended.Diagnostic.more (textstep%L.listEol_8 _)]
  exact path

theorem newline (live : Live w env shadow textpc%L.listEol s m) (site : LocationAt s loc) (gas : Nat) :
    ∃ t u, Frame s t newlineRegs ∧ Live w env shadow textpc%L.listEol_12 t u ∧ t.get .X13 = 0 ∧
      Console.cycle .terminal (gas+12) (.running none m) =
        output [13,10] (Console.cycle .terminal gas (.running none u)) := by
  obtain ⟨t,fr,zero,path⟩ := crlf site 0
  obtain ⟨u,rep,kept,_,same⟩ := Block.append (region := Interactive.Entry.Extended.Diagnostic.region)
    (g := 12) (dst := located textpc%L.listEol_12 t) (bs := [13,10]) live.here.rep path gas
  exact ⟨t,u,fr,live.move fr rep kept,zero,same⟩

end

/-! The writer leaves X4 at the byte after the zero terminator.
LIST can now advance X10 and, if present, load the next header. -/

section
open Interactive.Entry (compared_ge read_put)

variable {env : Spec.Environment} {pc pc' : Int64} {s t : CPU.State} {m u : MachineState}
  {gas : Nat} {pre post : List Row} {r : Row} {P : Invariant} {loc : Option Nat} {last : Nat}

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

end

/-! A successful poll writes exactly one line and then either asks
about another row or returns to the editor. -/

open Interactive.Entry (map_output encoded encoded_append output_match)
open Interactive.Entry.Flow (output_append)

variable {env : Runtime} {s t : CPU.State} {m u : MachineState} {n gas : Nat} {pre post : List Row}
  {r : Row} {P : Invariant} {loc : Option Nat} {last : Nat}

private theorem lift (env : Spec.Environment) (x : Spec.Response) :
    mapNext (fun state => ({env,state} : Spec.Session.Context)) (mapNext Spec.Session.resumeBasic x) =
      Spec.Session.lift env x := by
  induction x with
  | pure c => cases c <;> rfl
  | impure op k ih =>
    simp only [Spec.Session.lift,mapNext] at *
    congr 1
    exact funext ih

theorem equation (w : Spec.Workspace) (env : Runtime) (loc : Option Nat)
    (l : Spec.Line) (ls : List Spec.Line) :
    Spec.Session.transition .terminal (waiting w env loc (l::ls)) =
      output (encoded l.text) (output [13,10] (Spec.Session.lift env
        (Spec.listLines .terminal (env.reset.state {w with current := l.number} (.listing loc (l::ls))) loc ls))) := by
  let st : Spec.State := env.state w (.listing loc (l::ls))
  change mapNext (fun state => ({env,state} : Spec.Session.Context))
    (mapNext Spec.Session.resumeBasic (Spec.step .terminal st)) = _
  rw [lift,Spec.step]
  change Spec.Session.lift env (output (encoded (l.text ++ "\r\n")) _) = _
  rw [encoded_append,output_append,Spec.Session.lift,map_output,map_output]
  rfl

theorem resume (live : Live w env shadow textpc%L.writeLine s m)
    (p : Position w shadow pre (r::post)) (base : s.get .X10 = .ofNat 64 (address pre))
    (num : s.get .X5 = .ofNat 64 r.number) (site : LocationAt s loc) (_column : s.get .X13 = .ofNat 64 env.column)
    (bound : last ≤ 65529) (hi : s.get .X8 = .ofNat 64 last) :
    Matches (Related P) (Spec.Session.transition .terminal
      (waiting w env loc (r.source :: rows post last)))
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  obtain ⟨g,t,u,left,printed,shown⟩ := write live p base num (reserve := 64) (gas := Console.statementSlice) (by decide)
  have whereAt := site.keep (printed.preserved.reg _ (by decide)) (printed.preserved.reg _ (by decide))
  obtain ⟨k,rfl⟩ := splitGas g 12
  obtain ⟨v,b,fr,ready,zero,eol⟩ := newline printed.live whereAt k
  have pos : v.get .X4 = .ofNat 64 (address (pre ++ [r])) := by
    rw [fr.reg _ (by decide),printed.next]
    simp [address,start,records,Nat.add_assoc]
  rw [equation,shown,eol]
  apply output_match
  apply output_match
  exact following (env:=env.reset) (gas := k) ready (p.shift.current r.number) pos
    (whereAt.keep (fr.reg _ (by decide)) (fr.reg _ (by decide))) zero bound
    ((fr.reg _ (by decide)).trans ((printed.preserved.reg _ (by decide)).trans hi)) _ (by omega)

theorem correct {x : Spec.Session.Context} (wait : Suspended x m) :
    Matches (Related P) (Spec.Session.transition .terminal x)
      (Console.cycle .terminal Console.statementSlice (.running none m)) := by
  cases wait with
  | next live p base num site col bound hi => exact resume live p base num site col bound hi
  | stop live site col => exact break_correct live site col

end GWBasic.Proofs.Text.Control.Listing
