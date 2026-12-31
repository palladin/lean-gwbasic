import GWBasic.Proofs.Text.Expression.Symbols.Default
import GWBasic.Proofs.Text.Expression.Skip
import GWBasic.Proofs.Text.Expression.Calls.Remember

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Tokens)
open Interactive.Entry (Frame get_put splitGas compared_ge compared_eq get_compared)
open Interactive.Entry.Flow (packed head size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code spaces Datum Symbol NumericType)
open Temps (At)
open Calls (Space Slot)

variable {w : Spec.Workspace} {env : Runtime} {dst : Int64} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas n a i j p last : Nat} {r : Fragment} {xs ys : Code} {cs : List Char}
  {b : UInt8} {letter : Fin 26} {v : Datum} {k : Success} {sym : Symbol}

/-! The cursor difference counts every byte of the name before the length is capped at forty. -/

verify_text L.nextLetter_40 .. L.nextLetter_52

theorem limit (v : Nat) (small : v < 65536) :
    (!decide ((40 : Word) ≤ .ofNat 64 v) || (BitVec.ofNat 64 v == 40)) = true ↔ v ≤ 40 := by
  rw [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq,
    BitVec.le_def,←BitVec.toNat_inj,BitVec.toNat_ofNat]
  change ¬ 40 ≤ v % 2^64 ∨ v % 2^64 = 40 ↔ _
  omega

theorem difference (before : Cursor last (packed (source letter cs xs)) s)
    (cur : Cursor last (packed xs) t) :
    t.get .X4 - s.get .X4 = .ofNat 64 (cs.length+1) ∧ cs.length+1 < 65536 := by
  have bound := before.size
  have pos := before.ptr
  simp only [source,spelling,packedText,List.length_append,bytes,List.length_map,List.length_cons] at bound pos
  have := cur.fits
  rw [cur.ptr,pos,show last - (packed xs).length =
    last - (cs.length+1+(packed xs).length) + (cs.length+1) by omega,BitVec.ofNat_add]
  exact ⟨by rw [BitVec.add_comm,BitVec.add_sub_cancel],by omega⟩

theorem clamp (h : At n textpc%L.nextLetter_36 t m) (sp : Space m.data p)
    (start : Slot m.data (p+32) (s.get .X4))
    (before : Cursor last (packed (source letter cs xs)) s) (cur : Cursor last (packed xs) t)
    (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Frame t r [.X20] ∧ At n textpc%L.nameSuffix r u ∧
      r.get .X20 = .ofNat 64 (name letter cs).length ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+5) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,kb,eb⟩ := Calls.one h sp .X20 32 start (gas+4)
  have f : Frame t (t.put .X20 (s.get .X4)) [.X20] := Frame.refl.put (by decide)
  have path := steps% L.nextLetter_40 .. L.nextLetter_48 from (t.put .X20 (s.get .X4))
  obtain ⟨diff,bound⟩ := difference before cur
  have len : (name letter cs).length = min 40 (cs.length+1) := by simp [name,spelling];omega
  simp only [compared_ge,compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,diff] at path
  rw [eb,len]
  by_cases test : cs.length+1 ≤ 40
  · rw [ite_eq_left ((limit _ bound).mpr test)] at path
    obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk path (gas+1)
    exact ⟨g,_,u,by omega,(f.put (by decide)).cmp,hu,by simp [get_compared,get_put,Nat.min_eq_right test],
      kb.trans ku,eu⟩
  rw [ite_eq_right (mt (limit _ bound).mp test)] at path
  obtain ⟨g,u,le,hu,ku,eu⟩ := hb.walk (extendStep path (textstep%L.nextLetter_52 _)) gas
  exact ⟨g,_,u,le,((f.put (by decide)).cmp.put (by decide)),hu,
    by rw [get_put,ite_eq_left rfl,Nat.min_eq_left (by omega)];rfl,kb.trans ku,eu⟩

/-! Verify the four explicit type suffixes and the fallthrough to the default type. -/

verify_text L.nameSuffix_4 .. L.eatSuffix

abbrev suffixPC (b : UInt8) : Int64 := if explicit b then textpc%L.eatSuffix else textpc%L.skipNameSpace

theorem dispatch (k : NumericType) (tagged : s.get .X15 = Entry.Packed.width k)
    (byte : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t [.X15] ∧ t.get .X15 = tag (kind k b) ∧
      Path 9 textpc%L.nameSuffix_4 s (suffixPC b) t := by
  have eq : ∀ b : UInt8,
      (CPU.widen b = 36 ↔ b = 36) ∧ (CPU.widen b = 37 ↔ b = 37) ∧
      (CPU.widen b = 35 ↔ b = 35) ∧ (CPU.widen b = 33 ↔ b = 33) := by decide +kernel
  obtain ⟨dollar,percent,hash,bang⟩ := eq b
  have p0 := steps% L.nameSuffix_4 .. L.nameSuffix_8 from s
  simp only [compared_eq,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,dollar] at p0
  by_cases h0 : b = 36
  · rw [ite_eq_right (fun ne => ne h0)] at p0
    have path := extendStep (extendStep p0 (textstep%L.nameSuffix_12 _)) (textstep%L.nameSuffix_16 _)
    subst b
    exact ⟨_,Frame.refl.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h0] at p0
  have p1 := extendStep (extendStep p0 (textstep%L.nameInteger _)) (textstep%L.nameInteger_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,percent] at p1
  by_cases h1 : b = 37
  · rw [ite_eq_right (fun ne => ne h1)] at p1
    have path := extendStep (extendStep p1 (textstep%L.nameInteger_8 _)) (textstep%L.nameInteger_12 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h1] at p1
  have p2 := extendStep (extendStep p1 (textstep%L.nameDouble _)) (textstep%L.nameDouble_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,hash] at p2
  by_cases h2 : b = 35
  · rw [ite_eq_right (fun ne => ne h2)] at p2
    have path := extendStep (extendStep p2 (textstep%L.nameDouble_8 _)) (textstep%L.nameDouble_12 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h2] at p2
  have p3 := extendStep (extendStep p2 (textstep%L.nameSingle _)) (textstep%L.nameSingle_4 _)
  simp only [compared_eq,get_compared,byte,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,bang] at p3
  by_cases h3 : b = 33
  · rw [ite_eq_right (fun ne => ne h3)] at p3
    have path := extendStep p3 (textstep%L.nameSingle_8 _)
    subst b
    exact ⟨_,Frame.refl.cmp.cmp.cmp.cmp.put (by decide),by rw [get_put,ite_eq_left rfl];rfl,
      path.extend (by decide)⟩
  rw [ite_eq_left h3] at p3
  have no : explicit b = false := Bool.eq_false_iff.mpr (fun e => by have := (suffixByte b).mp e;simp [h0,h1,h2,h3] at this)
  simp only [suffixPC,no,Bool.false_eq_true,ite_false,kind,h0,h1,h2,h3]
  exact ⟨_,Frame.refl.cmp.cmp.cmp.cmp,by simp only [get_compared,tagged,tag],p3.extend (by decide)⟩

/-! Consume an explicit suffix, skip spaces, and retain the width for the binding table. -/

section
open Interactive.Entry (leading)

verify_text L.skipNameSpace .. L.skipNameSpace

theorem eat (h : Tokens xs) (cur : Cursor last (packed xs) s) :
    ∃ t, Frame s t [.X4] ∧ PointerAt last (packed (after xs)) t ∧
      Path 1 (suffixPC (head xs)) s textpc%L.skipNameSpace t := by
  unfold suffixPC after
  split
  · rename_i test
    obtain ⟨ys,e⟩ := Control.Path.symbol h (b:=head xs) rfl
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
      (by rcases (suffixByte _).mp test with eq|eq|eq|eq <;> rw [eq] <;> decide)
    generalize head xs = b at e
    subst xs
    exact ⟨_,Frame.refl.put (by decide),PointerAt.drop cur,.step (textstep%L.eatSuffix _)⟩
  · exact ⟨s,.refl,⟨cur.fits,cur.size,cur.data,cur.ptr⟩,.refl⟩

abbrev changes : List XReg := [.X0,.X1,.X4,.X15,.X19,.X27,.X30]

theorem setType (h : At n textpc%L.nameSuffix_4 s m)
    (id : Name r letter cs xs) (cur : Cursor last (packed xs) s)
    (tagged : s.get .X15 = Entry.Packed.width (defaultType env letter)) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.skipNameSpace_4 t u ∧
      Cursor last (packed (spaces (after xs))) t ∧ t.get .X15 = tag (symbol env letter cs xs).kind ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+16+leading (packed (after xs))*5) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  obtain ⟨a,fa,width,path⟩ := dispatch _ tagged cur.head
  obtain ⟨d,fd,ptr,step⟩ := eat id.tail.toTokens (Control.Reference.keep cur fa)
  have f : Frame s d changes := (fa.weaken (by decide)).trans (fd.weaken (by decide))
  obtain ⟨l,y,le,hy,ky,ey⟩ := h.walk (path.add step) (gas+6+leading (packed (after xs))*5)
  obtain ⟨q,rfl⟩ := splitGas l (6+leading (packed (after xs))*5)
  obtain ⟨t,u,ft,last',result,ku,eu⟩ := hy.skip (suffix id).2.2.1 ptr
    (dst:=textpc%L.skipNameSpace_4) (textstep%L.skipNameSpace _) q
  refine ⟨q,t,u,by omega,f.trans (ft.weaken (by decide)),last',result,
    (ft.reg _ (by decide)).trans ((fd.reg _ (by decide)).trans width),ky.trans ku,?_⟩
  rw [show gas+16+leading (packed (after xs))*5 = gas+6+leading (packed (after xs))*5+(9+1)
    by omega,ey,←Nat.add_assoc q,eu]

end

/-! Recording the name length and type leaves the return addresses and both index slots intact. -/

def Retained (d e : MachineData) (p off : Nat) :=
  ∀ i v, i+8 ≤ 262144 → (i+8 ≤ p+off ∨ p+off+8 ≤ i) → Slot d i v → Slot e i v

theorem Saved.write (h : Saved d p s) (hi : p+96 ≤ 262144)
    (keep : Retained d e p i) (off : i = 48 ∨ i = 56) : Saved e p s :=
  ⟨keep _ _ (by omega) (by omega) h.outer,keep _ _ (by omega) (by omega) h.back,
    keep _ _ (by omega) (by omega) h.two,keep _ _ (by omega) (by omega) h.stack,
    keep _ _ (by omega) (by omega) h.start,keep _ _ (by omega) (by omega) h.mode,
    keep _ _ (by omega) (by omega) h.first,keep _ _ (by omega) (by omega) h.second⟩

structure Header (d : MachineData) (p : Nat) (s : CPU.State) (sym : Symbol) : Prop
    extends Saved d p s where
  length : Slot d (p+48) (.ofNat 64 sym.name.length)
  width : Slot d (p+56) (tag sym.kind)

open Interactive.Entry (leading)

theorem stash (h : At n textpc%L.nameSuffix t m) (sp : Space m.data p)
    (saved : Saved m.data p s) (hi : p+96 ≤ 262144) (id : Name r letter cs xs)
    (cur : Cursor last (packed xs) t)
    (width : t.get .X15 = Entry.Packed.width (defaultType env letter))
    (len : t.get .X20 = .ofNat 64 (name letter cs).length) (gas : Nat) :
    ∃ g r u, gas ≤ g ∧ Frame t r changes ∧
      At n textpc%L.skipNameSpace_8 r u ∧ Space u.data p ∧
      Header u.data p s (symbol env letter cs xs) ∧ Cursor last (packed (spaces (after xs))) r ∧
      r.get .X15 = tag (symbol env letter cs xs).kind ∧ Calls.Preserved (p+96) m.data u.data ∧
      Console.cycle .terminal (gas+18+leading (packed (after xs))*5) (.running none m) =
        Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,hb,sb,kb,length,before,eb⟩ :=
    Calls.saveWord h sp (.reg .X20) 48 (by omega) hi (gas+1+16+leading (packed (after xs))*5)
  obtain ⟨j,a,v,le,fa,hv,cursor,val,kv,ev⟩ := setType hb id cur width (gas+1)
  have old := (saved.write hi before (.inl rfl)).keep sb hi kv
  obtain ⟨l,rfl⟩ := splitGas j 1
  obtain ⟨u,last',su,ku,w,ku',eu⟩ :=
    Calls.saveWord hv (sb.keep kv) (.reg .X15) 56 (by omega) hi l
  rw [Calls.value,len] at length
  rw [Calls.value,val] at w
  refine ⟨l,a,u,by omega,fa,last',su,⟨old.write hi ku' (.inr rfl),?_,w⟩,cursor,val,
    kb.trans ((Calls.Preserved.upper kv).trans ku),?_⟩
  · have := sp.lower
    exact ku' _ _ (by omega) (by omega) (length.keep (by omega) kv)
  · rw [show gas+18+leading (packed (after xs))*5 = gas+1+16+leading (packed (after xs))*5+1 by omega,
      eb,ev,eu]

end GWBasic.Proofs.Text.Expression.Symbols
