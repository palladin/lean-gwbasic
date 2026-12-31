import GWBasic.Proofs.Text.Control.Tokens
import GWBasic.Proofs.Interactive.Loop.Encoding
import GWBasic.Proofs.Text.Frames.Site
import GWBasic.Proofs.Interactive.Loop.Position

namespace GWBasic.Proofs.Text.Loop

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head_cons)
open Entry.Store.Extended (CodeOK tag tag_ok)
open Record (unpack)
open Spec (Code Token)

variable {xs ys zs : Code} {x y : Token} {s : CPU.State} {i : Nat}

/-! A packed text stream identifies its token list uniquely, including the extra reserved words. -/

private theorem charTag {c : Char} (a : Tokens (.char c :: xs)) (b : Tokens (y::ys))
    (eq : tag (.char c) = tag y) : y = .char c := by
  have allowed := a.ok c (by simp)
  have size : (tag y).toNat = c.toNat := by rw [←eq];exact Entry.Store.Extended.printable_byte allowed
  cases y with
  | char d =>
    have same := (Entry.Store.Extended.printable_byte (b.ok d (by simp))).symm.trans size
    rw [← Char.ofNat_toNat d,same,Char.ofNat_toNat]
  | keyword k =>
    have separate : ∀ k : Spec.Keyword, 126 < (keywordByte k).toNat ∧ ¬Statement.marker (keywordByte k) :=
      by intro k;cases k <;> decide +kernel
    obtain ⟨hi,no⟩ := separate k
    change (keywordByte k).toNat = c.toNat at size
    change c.toNat.toUInt8 = keywordByte k at eq
    rcases a.known c (by simp) with small | mark
    · omega
    exact False.elim (no (eq ▸ mark))
  | numeric v =>
    cases v <;> simp [tag,tokenBytes,Spec.Value.kind] at size <;> have := allowed.1 <;> omega
  | hex | octal => simp [tag,tokenBytes] at size;have := allowed.1;omega

private theorem token (a : Tokens (x::xs)) (b : Tokens (y::ys)) (eq : tag x = tag y) :
    (tokenBytes x).length = (tokenBytes y).length ∧ (tokenBytes x = tokenBytes y → x = y) := by
  by_cases left : ∃ c, x = .char c
  · obtain ⟨c,rfl⟩ := left
    rw [charTag a b eq]
    exact ⟨rfl,fun _ => rfl⟩
  by_cases right : ∃ c, y = .char c
  · obtain ⟨c,rfl⟩ := right
    rw [charTag b a eq.symm]
    exact ⟨rfl,fun _ => rfl⟩
  exact Entry.Flow.Loop.token (xs:=[]) (ys:=[])
    (fun c m => False.elim (left ⟨c,(List.mem_singleton.mp m).symm⟩))
    (fun c m => False.elim (right ⟨c,(List.mem_singleton.mp m).symm⟩)) eq

theorem unique (a : Tokens xs) (b : Tokens ys) (left : bytesAt s i (packed xs ++ [0]))
    (right : bytesAt s i (packed ys ++ [0])) : xs = ys := by
  refine Entry.Flow.Loop.uniqueOfToken Tokens.tail ?_ token a b left right
  intro xs h
  cases xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs => rw [head_cons];exact iff_of_false (tag_ok h.ok).1 (by simp)

theorem row (r : Row) : Tokens r.encoded.body := by
  refine ⟨Record.pack_ok _ _ ?_,Statement.valid r⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Entry.Store.Printable,Entry.Reader.char_code]
  exact r.legal.printable b hb

/-! Every token expands to at least one source token. Equal source suffixes of a single record start at the same packed byte. -/

private theorem shorter (ok : CodeOK (x::xs)) : (unpack xs).length < (unpack (x::xs)).length := by
  obtain ⟨a,as,h,_⟩ := Statement.expanded_head ok
  change _ < (Record.unpackToken x ++ unpack xs).length
  rw [h,List.length_append,List.length_cons]
  omega

private theorem proper (ok : CodeOK (x::ys++xs)) : unpack (x::ys++xs) ≠ unpack xs := by
  rw [List.cons_append] at *
  have lt := shorter ok
  rw [unpack,List.flatMap_append,List.length_append] at lt
  intro eq
  rw [eq,unpack] at lt
  omega

theorem suffix (ok : CodeOK zs) (a : List.IsSuffix xs zs) (b : List.IsSuffix ys zs)
    (same : unpack xs = unpack ys) : xs = ys := by
  obtain ⟨pre,rfl⟩ := a
  obtain ⟨post,eq⟩ := b
  induction pre generalizing post with
  | nil =>
    cases post with
    | nil => exact eq.symm
    | cons h t =>
      rw [←eq] at ok
      rw [List.nil_append] at eq
      rw [←eq] at same
      exact False.elim (proper ok same)
  | cons h t ih =>
    cases post with
    | nil =>
      rw [List.nil_append] at eq
      rw [eq] at same
      exact False.elim (proper ok same.symm)
    | cons =>
      rw [List.cons_append,List.cons_append] at eq
      exact ih ok.tail _ (List.cons.inj eq).2

/-! A saved NEXT target is a byte address. Its source identity is the line number and the exact unconsumed suffix. -/

open Statement (Fragment code)
open Frames (Site)
open Control (Live)
open Entry.Flow renaming address → positionOf

variable {w shadow : Spec.Workspace} {env : Runtime} {m : Kraken.AArch64.MachineState}
  {loc origin : Option Nat} {lines rest : List Spec.Line} {r q : Fragment} {stop last j : Nat}
  {pc : Int64}

private theorem sameNumber {ls : List Spec.Line} {a b : Spec.Line}
    (sorted : Entry.Store.Extended.Ordered ls) (left : a ∈ ls) (right : b ∈ ls)
    (num : a.number = b.number) : a = b := by
  induction ls with
  | nil => contradiction
  | cons h t ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact False.elim ((Nat.ne_of_lt (less _ r)) num)
    · exact False.elim ((Nat.ne_of_lt (less _ l)) num.symm)
    exact ih tail l r

private theorem endOfLine (live : Live w env shadow pc s m)
    (a : Site w shadow r s loc lines stop i) (b : Site w shadow q s origin rest last j) :
    (stop = last ↔ loc = origin) ∧ (loc = origin → r.origin.encoded.body = q.origin.encoded.body) := by
  have high {u post p} {z : Fragment} (pos : Control.Position w shadow p (z.origin::post))
      (endAt : u = Control.address p + 2 + (code z.origin).length) : u < 61440 := by
    have fits := (live.recordAt pos).fits
    rw [Entry.Store.Extended.record_length] at fits
    change Control.address p + (3 + (code z.origin).length) ≤ 61324 at fits
    omega
  cases a with
  | direct buf =>
    cases b with
    | direct mem =>
      have eq := unique (row r.origin) (row q.origin) buf mem
      exact ⟨iff_of_true (by unfold Fragment.stop code;rw [eq]) rfl,fun _ => eq⟩
    | stored pos =>
      have := high (z:=q) pos rfl
      exact ⟨iff_of_false (by unfold Fragment.stop;omega) (by simp),nofun⟩
  | stored pos =>
    cases b with
    | direct buf =>
      have := high (z:=r) pos rfl
      exact ⟨iff_of_false (by unfold Fragment.stop;omega) (by simp),nofun⟩
    | stored other =>
      have order := live.saved.table.valid.order
      have idx := Entry.Flow.Loop.index order pos.split other.split
      rw [Entry.Store.record_length,Entry.Store.record_length] at idx
      refine ⟨?_,fun eq => congrArg Spec.Line.body (sameNumber order ?_ ?_ (Option.some.inj eq))⟩
      · rw [Option.some.injEq]
        change _ ↔ r.origin.encoded.number = q.origin.encoded.number
        rw [←idx]
        unfold Control.address code Entry.Store.body Entry.Store.Extended.start Entry.Store.start
        unfold Entry.Store.records Entry.Store.Extended.records
        omega
      · rw [pos.split];simp
      · rw [other.split];simp

theorem samePosition (live : Live w env shadow pc s m)
    (a : Site w shadow r s loc lines stop i) (b : Site w shadow q s origin rest last j)
    (left : List.IsSuffix xs r.encoded.body) (right : List.IsSuffix ys q.encoded.body) :
    positionOf stop xs = positionOf last ys ↔ loc = origin ∧ unpack xs = unpack ys := by
  obtain ⟨index,root⟩ := endOfLine (env:=env) live a b
  have x := left.trans r.suffix
  have y := right.trans q.suffix
  constructor
  · intro eq
    obtain ⟨low,_,buf⟩ := Control.Stack.buffer (env:=env) live a left
    obtain ⟨lo,_,mem⟩ := Control.Stack.buffer (env:=env) live b right
    unfold positionOf size at eq
    rw [eq] at buf
    have same := unique ((row r.origin).sub x.subset) ((row q.origin).sub y.subset) buf mem
    subst ys
    exact ⟨index.mp (by omega),rfl⟩
  rintro ⟨line,body⟩
  rw [←root line] at y
  rw [suffix (row r.origin).ok x y body,index.mpr line]

end GWBasic.Proofs.Text.Loop
