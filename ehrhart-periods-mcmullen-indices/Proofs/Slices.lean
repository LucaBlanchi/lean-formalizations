module

public import Proofs.Raw
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EhrhartCaps.Cross
open Set
variable {ι : Type} [Fintype ι] {a j n : ℕ} {c : Cone} (S : Cross a c ι)

def sliceAt (j n h : ℕ) :=
  lattice (join (box (Fin j) (-(h:ℝ)) (n+h)) (S.sect h))

theorem slice_count (j n h : ℕ) :
    (S.sliceAt j n h).Finite ∧ (S.sliceAt j n h).ncard = c.slice a h * (n+2*h+1)^j := by
  have hb : (lattice (box (Fin j) (-(h:ℝ)) (n+h))).Finite ∧
        (lattice (box (Fin j) (-(h:ℝ)) (n+h))).ncard = (n+2*h+1)^j := by
    have e := box_count (ι:=Fin j) (-(h:ℤ)) (n+h)
    rw [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Fintype.card_fin,
      show (n:ℤ)+h+1- -h = ((n+2*h+1:ℕ):ℤ) by push_cast;ring,Int.toNat_natCast] at e
    exact e
  rw [sliceAt,lattice_join,Set.ncard_image_of_injective _ glue_inj,ncard_prod,hb.2,(S.cnt h).2,mul_comm]
  exact ⟨(hb.1.prod (S.cnt h).1).image _,rfl⟩

omit [Fintype ι] in
theorem level_eq (n : ℕ) (x : Space j ι) :
    (n:ℝ) - ((a:ℝ)+1) * ((n:ℝ) • x) none = n * depth a x := by
  simp only [depth,Pi.smul_apply,smul_eq_mul];ring

theorem point_iff (hn : 0 < n) (x : Space j ι) :
    x ∈ points (S.raw j).cap n ↔
      Grid x ∧ (let h := (n:ℝ)-((a:ℝ)+1)*x none;
                 h ≤ a^2*(n:ℝ) ∧ outX x ∈ box _ (-h) (n+h) ∧ outY x ∈ S.sect h) := by
  have hp : (0:ℝ)<n := by positivity
  simp only
  constructor
  · rintro ⟨hx,y,⟨⟨hy,hz⟩,ht⟩,rfl⟩
    rw [level_eq]
    refine ⟨hx,?_,fun i => ?_, S.scale hp.le hz⟩
    · have h : depth a y ≤ (a:ℝ)^2 := sub_nonpos.mp ht
      nlinarith
    · change -(n * depth a y) ≤ (n:ℝ)*outX y i ∧ (n:ℝ)*outX y i ≤ _
      constructor <;> linarith [mul_le_mul_of_nonneg_left (hy i).1 hp.le,
        mul_le_mul_of_nonneg_left (hy i).2 hp.le]
  · rintro ⟨hx,ht,hy,hz⟩
    let h := (n:ℝ)-((a:ℝ)+1)*x none
    have e : depth a ((n:ℝ)⁻¹ • x) = (n:ℝ)⁻¹*h := by
      unfold depth h
      rw [Pi.smul_apply,smul_eq_mul];field_simp
    refine ⟨hx,(n:ℝ)⁻¹ • x,⟨⟨?_,?_⟩,?_⟩,smul_inv_smul₀ hp.ne' _⟩
    · rw [e]
      intro i
      change -((n:ℝ)⁻¹*h) ≤ (n:ℝ)⁻¹ * outX x i ∧ (n:ℝ)⁻¹ * outX x i ≤ 1 + (n:ℝ)⁻¹*h
      have hh : -h ≤ outX x i ∧ outX x i ≤ n+h := hy i
      constructor <;> field_simp <;> linarith [hh.1,hh.2]
    · rw [e]
      exact S.scale (inv_pos.mpr hp).le hz
    · change depth a _ - _ ≤ _
      rw [e]
      apply sub_nonpos.mpr
      exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_comm];exact ht)

noncomputable def sliceZ (a n h : ℕ) := ((n:ℝ)-h)/(a+1)

theorem slice_iff (hn : 0 < n) (x : Space j ι) :
    x ∈ points (S.raw j).cap n ↔ ∃ h ∈ (Finset.range (a^2*n+1)).filter
      (fun h => h % (a+1) = n % (a+1)), x none = sliceZ a n h ∧ x ∘ some ∈ S.sliceAt j n h := by
  rw [point_iff S hn]
  have hp : (a:ℝ)+1 ≠ 0 := by positivity
  constructor
  · rintro ⟨hg,ht,hx,hy⟩
    obtain ⟨z,hz⟩ := hg none
    have hh : 0 ≤ (n:ℤ)-(a+1:ℤ)*z := by
      have e := S.nn hy
      rw [hz] at e
      exact_mod_cast e
    let h := ((n:ℤ)-(a+1:ℤ)*z).toNat
    have e : (h:ℤ) = n-(a+1:ℤ)*z := Int.toNat_of_nonneg hh
    have e' : (n:ℝ)-((a:ℝ)+1)*x none = h := by
      rw [hz,←Int.cast_natCast (R:=ℝ) h,e];push_cast;rfl
    have l : h ≤ a^2*n := by rw [e'] at ht;exact_mod_cast ht
    have k : h ≡ n [MOD a+1] := by
      rw [Nat.modEq_iff_dvd,e]
      exact ⟨z,by push_cast;ring⟩
    rw [e'] at hx hy
    refine ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k⟩,?_,fun i => hg (some i),hx,hy⟩
    rw [sliceZ,eq_div_iff hp];linarith
  · rintro ⟨h,hh,he,hg,hx,hy⟩
    obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hh
    obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp (show h ≡ n [MOD a+1] from hm)
    have e : (n:ℝ)-((a:ℝ)+1)*x none = h := by
      rw [he,sliceZ,mul_div_cancel₀ _ hp];ring
    rw [e]
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    refine ⟨?_,by exact_mod_cast l,hx,hy⟩
    rintro (_|i)
    · refine ⟨z,?_⟩
      rw [he,sliceZ,div_eq_iff hp,mul_comm]
      exact_mod_cast hz
    · exact hg i

theorem raw_nonempty (j : ℕ) : (S.raw j).cap.Nonempty := by
  have e : push (1/((a:ℝ)+1)) (0:Fin j ⊕ ι → ℝ) ∈ S.layer j 0 := by
    rw [layer_eq,sub_zero]
    refine ⟨0,⟨?_,?_⟩,rfl⟩
    · intro i; simp
    · rw [S.zero];exact rfl
  exact ⟨_,e.1,sub_nonpos.mpr (e.2.le.trans (sq_nonneg _))⟩

theorem raw_count (j : ℕ) : L (S.raw j).cap = (Cap.mk j c).count a := by
  funext n
  by_cases hn : n=0
  · subst n
    have e : points (S.raw j).cap 0 = {0} := by
      ext x
      obtain ⟨y,hy⟩ := S.raw_nonempty j
      constructor
      · rintro ⟨_,w,_,rfl⟩;simp
      · rintro rfl; exact ⟨Grid.zero,y,hy,by simp⟩
    have h : c.slice a 0 = 1 := by
      have h := (S.cnt 0).2
      have e : lattice (S.sect 0) = {0} := by rw [S.zero];ext; simp +contextual [lattice,Grid.zero]
      simpa [e] using h.symm
    simp [L,e,Cap.count,h]
  have hi : Function.Injective (sliceZ a n) := by
    intro x y he
    unfold sliceZ at he
    have h := (div_left_inj' (show (a:ℝ)+1 ≠ 0 by positivity)).mp he
    exact Nat.cast_injective (R:=ℝ) (sub_right_injective h)
  have e := count_fibres _ _ _ _ _ hi (fun i _ => S.slice_count j n i)
    (S.slice_iff (j:=j) (Nat.pos_of_ne_zero hn))
  rw [L,e.2,Cap.count,Finset.sum_filter]
  simp
end EhrhartCaps.Cross
