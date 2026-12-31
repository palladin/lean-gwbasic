import GWBasic.Proofs.Text.Loop.Reservation

/-! The two saved cursor addresses and the validated optional counter turn the reservation into an actual loop frame. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry.Flow (packed size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base tagOf word)
open Statement (Cursor Fragment)
open Expression (Input)
open Record (unpack)
open Spec (Code NumericType Counter Header)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState)
open Entry.Flow.Loop (arguments room)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m : MachineState} {s : CPU.State} {stop gas : Nat} {pc : Int64} {r : Fragment} {xs ys : Code}
  {i : Fin 26} {kind : NumericType} {b : UInt8} {c : Counter} {P : Invariant} {p exit : Spec.Cursor}
  {hdr : Header} {pending : Spec.Pending}

def exitFragment (input : Input r xs) : Fragment :=
  ⟨r.origin,⟨r.source.number,unpack xs,none⟩,⟨r.encoded.number,xs,none⟩,
    input.suffix.trans r.suffix,rfl,input.shape,.inl input.aligned⟩

theorem commit (a : HeaderAt w shadow env p hdr s i kind) (h : Searching w env shadow loc lines pc s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (valid : ∀ x tail, Spec.variable? (unpack xs) = some (x,tail) → x = hdr.name) :
    Active w {env with stack:=.loop (makeCounter hdr p ⟨loc,unpack xs,lines⟩)::env.stack}
      shadow loc lines pc s m := by
  let c := makeCounter hdr p ⟨loc,unpack xs,lines⟩
  have ne : tagOf i kind ≠ 0 := by
    have nonzero : ∀ j : Fin 26, tagOf j kind ≠ 0 := by cases kind <;> decide +kernel
    exact nonzero i
  have site : SourceAt w shadow (exitFragment input) s loc lines stop := by
    cases src with
    | direct buf => exact .direct buf
    | stored pos b mode num => exact .stored pos b mode num
  obtain ⟨j,place,_⟩ := siteOf site
  have cell : Frames.Cell w shadow s (base env.stack.length) (.loop c) :=
    .loop ne a.data.tag a.saved ⟨i,kind,exitFragment input,stop,j,rfl,a.data.params _ _,
      input.ok,rfl,place,addr,valid⟩
  exact ⟨h.toLive,h.origin,h.column,a.room,h.frames.size,.cons cell h.frames.cells⟩

def launch (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending)
    (p exit : Spec.Cursor) (hdr : Header) :=
  let c := makeCounter hdr p exit
  let state := Spec.store {env.state w pending with stack:=.loop c::env.stack} c.name hdr.start
  lift env (if Spec.pastLimit hdr.start hdr.bound hdr.stride then Spec.iterate .terminal state exit
    else Spec.advance .terminal state p)

theorem beginLoop (a : HeaderAt w shadow env p hdr s i kind)
    (h : Searching w env shadow loc lines textpc%L.initCounter s m)
    (src : SourceAt w shadow r s loc lines stop) (input : Input r xs)
    (addr : bytesAt s (base env.stack.length+12) (word (positionOf stop xs)))
    (valid : ∀ x tail, Spec.variable? (unpack xs) = some (x,tail) → x = hdr.name)
    (tail : After r ys (arguments (unpack xs))) (cur : Cursor stop (packed ys) s)
    (pending : Spec.Pending) (enough : cost env.stack + 80400 ≤ gas) :
    Matches (Related P) (launch env w pending p ⟨loc,unpack xs,lines⟩ hdr)
      (Console.cycle .terminal gas (.running none m)) :=
  initCounter pending (commit a h src input addr valid) rfl rfl src tail cur
    (a.data.params _ _) a.dest a.ptr a.data.first a.data.typed enough

end GWBasic.Proofs.Text.Loop
