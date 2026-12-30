import GWBasic.Proofs.Text.Expression.Symbols.Loop
import GWBasic.Proofs.Text.Expression.Calls.Clear
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Expression.Calls.Links
import GWBasic.Proofs.Text.Expression.Calls.Frame

/-! The name lookup routine saves its caller, input pointer and mode. Both index slots start at zero. -/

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


structure Saved (d : MachineData) (p : Nat) (s : CPU.State) : Prop where
  outer : Slot d p (s.get .X28)
  back : Slot d (p+8) (s.get .X30)
  two : Slot d (p+16) (s.get .X2)
  stack : Slot d (p+24) (s.get .X6)
  start : Slot d (p+32) (s.get .X4)
  mode : Slot d (p+40) (s.get .X3)
  first : Slot d (p+64) 0
  second : Slot d (p+72) 0

theorem Saved.keep (h : Saved d p s) (sp : Space d p) (hi : p+96 ≤ 262144)
    (k : CPU.PreservesUpper d e) : Saved e p s := by
  have := sp.lower
  exact ⟨h.outer.keep (by omega) k,h.back.keep (by omega) k,h.two.keep (by omega) k,
    h.stack.keep (by omega) k,h.start.keep (by omega) k,h.mode.keep (by omega) k,
    h.first.keep (by omega) k,h.second.keep (by omega) k⟩

theorem save (h : At n textpc%L.lookup s m) (sp : Space m.data (p+96))
    (lo : 196608 ≤ p) (gas : Nat) :
    ∃ b, At n textpc%L.lookup_20 s b ∧ Space b.data p ∧
      Calls.Preserved (p+96) m.data b.data ∧ Saved b.data p s ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have hi := sp.upper
  have sub := Calls.sub (off := 96) sp (by omega) textpc%L.lookup
  rw [Nat.add_sub_cancel] at sub
  obtain ⟨b,hb,sb,kb,_,eb⟩ := Calls.adjust (cap := p+96) h sp lo (by omega)
    (by have := sp.aligned;omega) sub (gas+4)
  obtain ⟨d,hd,sd,kd,d28,d30,_,ed⟩ := Calls.store hb sb .X28 .X30 0 (by omega) hi (gas+3)
  obtain ⟨a,ha,sa,ka,a2,a6,keepA,ea⟩ := Calls.store hd sd .X2 .X6 16 (by omega) hi (gas+2)
  obtain ⟨v,hv,sv,kv,v4,v3,keepV,ev⟩ := Calls.store ha sa .X4 .X3 32 (by omega) hi (gas+1)
  obtain ⟨u,hu,su,ku,u1,u2,keepU,eu⟩ := Calls.clearPair hv sv 64 (by omega) hi gas
  refine ⟨u,hu,su,(((kb.trans kd).trans ka).trans kv).trans ku,?_,
    eb.trans (ed.trans (ea.trans (ev.trans eu)))⟩
  refine ⟨?_,?_,?_,?_,?_,?_,u1,u2⟩
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d28))
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) (keepA _ _ (by omega) (by omega) d30))
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) a2)
  · exact keepU _ _ (by omega) (by omega) (keepV _ _ (by omega) (by omega) a6)
  · exact keepU _ _ (by omega) (by omega) v4
  · exact keepU _ _ (by omega) (by omega) v3

end GWBasic.Proofs.Text.Expression.Symbols
