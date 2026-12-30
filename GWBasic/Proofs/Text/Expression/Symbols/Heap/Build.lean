import GWBasic.Proofs.Text.Expression.Symbols.Heap.Initialize

/-! Assemble the entire record inside its reserved interval without touching the source line. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

namespace Heap

open Spec (Binding)
open Variables (contains occupied entries entry chars view)
open ImageIndex (opcode codeSize)
variable {row : Binding} {older rows : List Binding} {x y : Word} {ptr off : Nat}

variable {ctx : Context st dst ret}

variable {dims : List Nat} {ans : Option Nat}

open Spec.Action (resolve allocate)
variable {done : Action.Done (Binding × Nat)}

open Interactive.Entry (Writes get_write byte_widen)


def cost (sym : Symbol) (ix : List Nat) := 4*payloadSize sym ix + 1 + 5*sym.name.length + 2 + 6

theorem build (h : At n textpc%L.haveTop_24 s m)
    (q : Query ptr dim sym ix s) (amt : Amount sym ix s) (lim : Indices ix)
    (base : s.get .X27 = .ofNat 64 p) (pos : s.get .X19 = .ofNat 64 p)
    (old : s.get .X22 = .ofNat 64 (Variables.address rows))
    (small : 0 < sym.name.length ∧ sym.name.length ≤ 40)
    (lhs : ptr+sym.name.length ≤ 63600) (fit : p+(fresh sym ix).size ≤ 61324)
    (away : ptr+sym.name.length ≤ p ∨ p+(fresh sym ix).size ≤ ptr)
    (buf : bytesAt s ptr (chars sym.name)) (gas : Nat) :
    ∃ t u, Patch s t p (p+(fresh sym ix).size) ∧ Built t p sym ix rows ∧ At n resolved t u ∧
      CPU.PreservesUpper m.data u.data ∧ t.get .X19 = .ofNat 64 (p+56) ∧
      Console.cycle .terminal (gas+cost sym ix) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let c := gas+4*payloadSize sym ix+1
  let j := c+5*sym.name.length+2
  have lt := (amount sym lim).1
  have sum := total sym lim
  obtain ⟨a,l,wa,hl,kl,el⟩ := prefixStores h q lim small.2 base old (by omega) (j+2)
  have sizeA := prefixLen (sym:=sym) (ix:=ix) (rows:=rows)
  have sizeB := dimsLen (ix:=ix)
  have sizeC := lengths sym
  have sizeD := List.length_replicate (n:=payloadSize sym ix) (a:=(0:UInt8))
  have fa : Patch s a p (p+5) := Patch.written wa (by omega) (by omega) (by omega)
  have aa : Amount sym ix a := ⟨(wa.reg _ (by decide)).trans amt.bytes,
    (wa.reg _ (by decide)).trans amt.width,(wa.reg _ (by decide)).trans amt.height⟩
  obtain ⟨b,v,wb,hv,kv,ev⟩ := storeDimensions hl aa lim ((wa.reg _ (by decide)).trans base) (by omega) j
  have fb : Patch a b (p+6) (p+10) := Patch.written wb (by omega) (by omega) (by omega)
  have source := fb.keep (fa.keep buf (by omega) (by omega)) (by omega) (by omega)
  have reg : ∀ r : XReg, b.get r = s.get r :=
    fun r => (wb.reg _ (by simp)).trans (wa.reg _ (by simp))
  obtain ⟨d,k,wd,hk,kk,ek⟩ := writeName hv ((reg _).trans q.name) ((reg _).trans base)
    ((reg _).trans q.length) small lhs (by omega) (by omega) source c
  have fd : Patch b d (p+10) (p+56) := Patch.written wd (by omega) (by omega) (by omega)
  obtain ⟨t,u,wt,hu,ku,atCell,eu⟩ := zeroAll hk ((wd.reg _ (by decide)).trans ((reg _).trans base))
    ((wd.reg _ (by decide)).trans ((reg _).trans pos)) ((wd.reg _ (by decide)).trans ((reg _).trans amt.bytes))
    lim fit gas
  have ft : Patch d t (p+56) (p+(fresh sym ix).size) := Patch.written wt (by omega) (by omega) (by omega)
  have all : Patch s t p (p+(fresh sym ix).size) :=
    (fa.expand (by omega) (by omega)).trans ((fb.expand (by omega) (by omega)).trans
      ((fd.expand (by omega) (by omega)).trans (ft.expand (by omega) (by omega))))
  refine ⟨t,u,all,⟨?_,?_,?_,wt.bytes (by omega)⟩,hu,kl.trans (kv.trans (kk.trans ku)),atCell,?_⟩
  · exact ft.keep (fd.keep (fb.keep (wa.bytes (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  · exact ft.keep (fd.keep (wb.bytes (by omega)) (by omega) (by omega)) (by omega) (by omega)
  · exact ft.keep (wd.bytes (by omega)) (by omega) (by omega)
  rw [show gas+cost sym ix = j+2+4 by unfold cost j c;omega]
  exact el.trans (ev.trans (ek.trans eu))

end Heap

end GWBasic.Proofs.Text.Expression.Symbols
