import GWBasic.Proofs.Text.NumericInput.Filter
import GWBasic.Proofs.Text.NumericInput.Normalized
import GWBasic.Proofs.Text.Statement.Limits

/-! Scan the normalized response with the text keyword table. The packed answer is independent of the suspended command, even in direct mode. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}
open Entry.Flow (packed size)
open Entry.Flow.Input (environment directLine)
open Entry.Flow.Input.Extended.Scanner (beginScan finishScan)
open Entry.Scan.Extended (region)
open Entry.Reader (chars)
open Spec.Tokenizer (scanLine)
open Control (Tokens)
open Record (unpack)
open Spec (Code)
variable {xs ys : Code}

structure Data (xs : Code) (v : CPU.State) : Prop where
  source : Normalized xs
  bound : size xs ≤ 1275
  bytes : bytesAt v 63240 (packed xs ++ [0])

theorem scanned (h : Held w env shadow s textpc%L.scanPlain t u) (row : Entry.Flow.Input.Row line t)
    (ok : LineOK line) (no : 32 ∉ line) (enough : reserve+784000 ≤ gas) :
    ∃ g v y xs, reserve ≤ g ∧ Held w env shadow s textpc%L.answerReady_12 v y ∧
      Data xs v ∧ unpack xs = (scanLine (chars line) Spec.textKeywords).1 ∧
      Console.cycle .terminal gas (.running none u) =
        output (warnings (scanLine (chars line) Spec.textKeywords).2)
          (Console.cycle .terminal g (.running none y)) := by
  let r : Row := ⟨65534,line,ok⟩
  have tokens : Tokens r.encoded.body := by
    refine ⟨Record.pack_ok _ _ ?_,Statement.valid r⟩
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    rw [Entry.Store.Printable,Entry.Reader.char_code]
    exact ok.printable b hb
  have same : scanLine (chars line) Spec.textKeywords =
      scanLine.loop Spec.textKeywords line.length false (chars line) := by
    simp only [scanLine,Entry.Flow.Input.trimmed no,show (chars line).length = line.length by simp [chars]]
  have lim : t.get .X11 = .ofNat 64 (1024+Spec.used shadow.lines) := by
    rw [h.live.limit,← program_size]
  obtain ⟨j,rfl⟩ := splitGas gas 2
  obtain ⟨a,step,tape⟩ := beginScan row ok h.live.stored lim h.zero 0
  obtain ⟨b,rep,high,began⟩ := Block.silent h.live.here.rep step j
  have len : line.length ≤ 255 := ok.bound
  obtain ⟨i,k,c,mode,ready,left,run⟩ := Entry.Scan.Extended.loop line.length (Nat.le_refl _) tape
    (by unfold Entry.Scan.allowance; omega : reserve+6+4+Entry.Scan.allowance line ≤ j)
  rw [repeat_warning] at run
  unfold Entry.Scan.Extended.exec at run
  rw [Block.exit (region:=region) (pc:=textpc%L.scanned) (by decide +kernel)] at run
  obtain ⟨d,state,more,_,path⟩ := Block.emits rep run
  have bytes : packed r.encoded.body = stream line.length false (chars line) := Record.pack_bytes ..
  rw [← bytes] at ready
  obtain ⟨g,rfl⟩ := splitGas k 6
  obtain ⟨v,last,keep,zero,mem⟩ := finishScan h.live.stored lim ready 0
  obtain ⟨y,atEnd,upper,final⟩ := Block.silent state last g
  refine ⟨g,v,y,r.encoded.body,by omega,h.advance keep zero atEnd (high.trans (more.trans upper)),
    ⟨normalizedRow r no tokens,Statement.code_bound r,mem⟩,by rw [same];exact Record.row r,?_⟩
  rw [same,began,path,final]

end GWBasic.Proofs.Text.NumericInput
