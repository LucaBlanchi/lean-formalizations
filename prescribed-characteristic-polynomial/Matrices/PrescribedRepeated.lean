module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Matrices.QuarticFibers
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Matrices.Prescribed

open Finset Polynomial
noncomputable section

def weight (k : ℕ) := (k+1)*k/2

theorem weight_two (k : ℕ) : 2*weight k = (k+1)*k := by
  have hh := sum_range_id_mul_two (k+1)
  rw [Nat.add_sub_cancel] at hh
  unfold weight
  rw [← hh,Nat.mul_div_cancel _ (by decide : 0 < 2),mul_comm]

def coeffCost (n : ℕ) := (2 * max 1 (n:ℝ))^n

theorem coeffCost_ge (n : ℕ) : 1 ≤ coeffCost n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _))

def factorBox (n k : ℕ) (T : ℝ) : Finset ℤ[X] :=
  (Fintype.piFinset (fun i : Fin (k+1) => intInterval (coeffCost n*T^(k-i.val)))).image
    (fun c => ∑ i : Fin (k+1),C (c i) * X^i.val)

theorem factorBox_mem {n k : ℕ} {A : IntSquare n} {T : ℝ} (ht : 0 ≤ T)
    (ha : IntEntryBound T A) {P : ℤ[X]} (hp : P.Monic) (hd : P ∣ A.charpoly)
    (hk : P.natDegree = k) : P ∈ factorBox n k T := by
  refine mem_image.mpr ⟨fun i => P.coeff i.val,Fintype.mem_piFinset.mpr (fun i =>
    mem_intInterval.mpr ?_),?_⟩
  · have hb := factor_coefficient_bound ht ha hp hd i.val
    rwa [hk] at hb
  · rw [Fin.sum_univ_eq_sum_range (fun j => C (P.coeff j) * X^j)]
    exact (P.as_sum_range_C_mul_X_pow' (n := k+1) (by omega)).symm

theorem factorBox_card (n k : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    ((factorBox n k T).card : ℝ) ≤ (3 * coeffCost n)^(k+1) * T^weight k := by
  unfold factorBox
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [Fintype.card_piFinset,Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
    (intInterval_card_bound (one_le_mul_of_one_le_of_one_le (coeffCost_ge n)
      (show 1 ≤ T^(k-i.val) from one_le_pow₀ ht))).2)).trans ?_
  simp only [← mul_assoc,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  have hw : (∑ i : Fin (k+1),(k-i.val)) = weight k := by
    calc
      _ = ∑ i : Fin (k+1),i.val := by
        rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (k+1) => i.val)]
        apply sum_congr rfl
        intro i _
        simp [Fin.revPerm,Fin.rev]
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun j => j),sum_range_id]
        rfl
  rw [hw,mul_pow]

end
end Matrices.Prescribed
namespace Matrices.Prescribed

open Finset Polynomial
noncomputable section

def repeated {n : ℕ} (A : IntSquare n) : Prop :=
  ¬ (A.map (Int.castRingHom ℂ)).charpoly.Separable

def defective {n : ℕ} (A : IntSquare n) : Prop :=
  ¬ Module.End.IsSemisimple (A.map (Int.castRingHom ℂ)).toLin'

theorem defective_repeated {n : ℕ} {A : IntSquare n} (hd : defective A) : repeated A := by
  intro h
  apply hd
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree ?_
  rw [← Matrix.charpoly_toLin',LinearMap.aeval_self_charpoly]

set_option maxHeartbeats 600000 in
theorem square_factor {n : ℕ} {A : IntSquare n} (hr : repeated A) :
    ∃ P Q : ℤ[X],P.Monic ∧ Q.Monic ∧ 0 < P.natDegree ∧ A.charpoly = P^2 * Q := by
  let F := (A.map (Int.castRingHom ℚ)).charpoly
  have hn : ¬ Squarefree F := by
    intro hs
    apply hr
    have hh : (F.map (algebraMap ℚ ℂ)).Separable := (PerfectField.separable_iff_squarefree.mpr hs).map
    unfold F at hh
    rw [Matrix.charpoly_map,Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _] at hh
    rw [Matrix.charpoly_map]
    exact hh
  unfold Squarefree at hn
  push Not at hn
  obtain ⟨p,hp,hu⟩ := hn
  have hf : F.Monic := Matrix.charpoly_monic _
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [hf.ne_zero] at hp
  let f := p * C p.leadingCoeff⁻¹
  have hm : f.Monic := monic_mul_leadingCoeff_inv hp0
  have hk : 0 < f.natDegree := hm.natDegree_pos_of_not_isUnit fun u =>
    hu (isUnit_of_dvd_unit (dvd_mul_right _ _) u)
  have hdf : f^2 ∣ F := by
    have he : f ∣ p :=
      ⟨C p.leadingCoeff,by
        rw [show f = p * C p.leadingCoeff⁻¹ from rfl, mul_assoc,← C_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0),
          C_1,mul_one]⟩
    exact (pow_dvd_pow_of_dvd he 2).trans (by rwa [sq])
  obtain ⟨g,hg⟩ := hdf
  have hgm : g.Monic := (hm.pow 2).of_mul_monic_left (hg ▸ hf)
  obtain ⟨P,hP,_,hpf,hdeg⟩ := rational_charpoly_factor_integral (A := A) hm
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_of_mul_right_eq _ hg.symm))
  obtain ⟨Q,hQ,_,hqg,_⟩ := rational_charpoly_factor_integral (A := A) hgm
    (dvd_of_mul_left_eq _ hg.symm)
  refine ⟨P,Q,hP,hQ,hdeg ▸ hk,Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  rw [Polynomial.map_mul,Polynomial.map_pow,hpf,hqg,← hg]
  exact (A.charpoly_map _).symm

end
end Matrices.Prescribed
namespace Matrices.Prescribed

open Finset Polynomial
noncomputable section

def boxWith (n : ℕ) (T : ℝ) (P : IntSquare n → Prop) : Finset (IntSquare n) :=
  ((intEntryBound_finite n T).subset
    (show {A : IntSquare n | IntEntryBound T A ∧ P A} ⊆ _ from fun _ h => h.1)).toFinset

@[simp] theorem mem_boxWith {n : ℕ} {T : ℝ} {P : IntSquare n → Prop} {A : IntSquare n} :
    A ∈ boxWith n T P ↔ IntEntryBound T A ∧ P A := Set.Finite.mem_toFinset _

def repeatedImage (n k : ℕ) (T : ℝ) :=
  (factorBox n k T ×ˢ factorBox n (n-2*k) T).image (fun p => p.1^2 * p.2)

theorem repeated_subset (n : ℕ) {T : ℝ} (ht : 0 ≤ T) :
    (boxWith n T repeated).image Matrix.charpoly ⊆
      (Icc 1 (n/2)).biUnion fun k => repeatedImage n k T := by
  intro F hF
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hF
  obtain ⟨hb,hr⟩ := mem_boxWith.mp ha
  obtain ⟨P,Q,hp,hq,hk,he⟩ := square_factor hr
  have hd := congrArg natDegree he
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,natDegree_mul (hp.pow _).ne_zero hq.ne_zero,
    natDegree_pow] at hd
  refine mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hk,by omega⟩,?_⟩
  refine mem_image.mpr ⟨(P,Q),mem_product.mpr ⟨?_,?_⟩,he.symm⟩
  · exact factorBox_mem ht hb hp (by rw [he,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) rfl
  · exact factorBox_mem ht hb hq (dvd_of_mul_left_eq _ he.symm) (by change Q.natDegree = _;omega)

theorem weight_bound {n k : ℕ} (hk : k ∈ Icc 1 (n/2)) :
    (weight k : ℝ) + weight (n-2*k) + (n:ℝ)*(n-1)/2 ≤ (n:ℝ)^2-2*n+2 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  let l := n-2*k
  have h : (n:ℝ) = 2*k+(l:ℝ) := by exact_mod_cast (show n = 2*k+l by unfold l;omega)
  have he (m : ℕ) : 2*(weight m:ℝ) = ((m:ℝ)+1)*m := by exact_mod_cast weight_two m
  have hc : ((k:ℝ)-1)*(3*k+4*l-4) ≥ 0 := by
    rcases h₁.eq_or_lt with he|hl
    · simp [← he]
    exact mul_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h₁))
      (by linarith [show (2:ℝ) ≤ k by exact_mod_cast hl,Nat.cast_nonneg (α := ℝ) l])
  change (weight k : ℝ) + weight l + _ ≤ _
  rw [h]
  nlinarith [he k,he l]

def repeatCost (n k : ℕ) := (3*coeffCost n)^(k+1)*(3*coeffCost n)^(n-2*k+1)

theorem repeated_upper {n : ℕ} (hu : UniformBound n) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {T : ℝ},2 ≤ T →
      ((boxWith n T repeated).card : ℝ) ≤ C*T^((n:ℝ)^2-2*n+2+ε) := by
  obtain ⟨C,hC,h⟩ := integerCharpoly_bound hu he
  let D := ∑ k ∈ Icc 1 (n/2),repeatCost n k * C
  have hD : 0 ≤ D := sum_nonneg fun k _ => by unfold repeatCost coeffCost;positivity
  refine ⟨D+1,by positivity,?_⟩
  intro T ht
  have ht' : 1 ≤ T := by linarith
  refine (h ht _ (fun A hA => (mem_boxWith.mp hA).1)).trans ?_
  have hi := (card_le_card (repeated_subset n (T := T) (by linarith))).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  unfold D
  rw [Nat.cast_sum,sum_mul,sum_mul]
  refine sum_le_sum fun k hk => ?_
  have h₁ : ((repeatedImage n k T).card : ℝ) ≤
      repeatCost n k * (T^weight k * T^weight (n-2*k)) := by
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    refine (mul_le_mul (factorBox_card n k ht') (factorBox_card n (n-2*k) ht')
      (by positivity) (by unfold coeffCost;positivity)).trans_eq ?_
    unfold repeatCost
    ring
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [← Real.rpow_natCast T (weight k),← Real.rpow_natCast T (weight (n-2*k)),
    ← Real.rpow_add (by positivity)]
  have he' : (T^((weight k:ℝ) + weight (n-2*k))) * T^((n:ℝ)*(n-1)/2+ε) ≤
      T^((n:ℝ)^2-2*n+2+ε) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le ht' (by linarith [weight_bound hk])
  have hb := mul_le_mul_of_nonneg_left he' (show 0 ≤ repeatCost n k * C by
    unfold repeatCost coeffCost;positivity)
  convert hb using 1;ring

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open Matrix Module Finset
noncomputable section

def jordanTop {n : ℕ} (a b : ℤ) (M : Fin (n+2) → Fin n → ℤ) : IntSquare (n+2) :=
  Matrix.of fun i => Fin.cases (if i=0 then a else 0)
    (Fin.cases (if i=0 then b else if i=1 then a else 0) (M i))

@[simp] theorem jordanTop_one {n : ℕ} (a b : ℤ) (M : Fin (n+2) → Fin n → ℤ) (i) :
    jordanTop a b M i 1 = if i=0 then b else if i=1 then a else 0 := by
  change jordanTop a b M i (Fin.succ 0) = _
  simp only [jordanTop,of_apply,Fin.cases_succ,Fin.cases_zero]

theorem jordanTop_defective {n : ℕ} (a b : ℤ) (M : Fin (n+2) → Fin n → ℤ)
    (hb : b ≠ 0) : defective (jordanTop a b M) := by
  let A : Module.End ℂ (Fin (n+2) → ℂ) := ((jordanTop a b M).map (Int.castRingHom ℂ)).toLin'
  let x : Fin (n+2) → ℂ := Pi.single 0 (b:ℂ)
  let y : Fin (n+2) → ℂ := Pi.single 1 1
  let B := A - (a:ℂ) • 1
  have hx : B x = 0 := by
    ext1 i
    change (A x - (a:ℂ) • x) i = 0
    simp only [A,x,Pi.sub_apply,Pi.smul_apply,Matrix.toLin'_apply,Matrix.mulVec_single]
    by_cases h : i = 0 <;> simp [jordanTop,h]
  have hy : B y = x := by
    ext1 i
    change (A y - (a:ℂ) • y) i = x i
    simp only [A,y,Pi.sub_apply,Pi.smul_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one]
    by_cases h : i=0
    · subst i
      simp [x]
    by_cases h' : i=1
    · subst i
      simp [x]
    simp [x,h,h']
  have hn : x ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [x,hb] at hh
  intro hd
  have hh : A.IsFinitelySemisimple := Module.End.IsSemisimple.isFinitelySemisimple hd
  have hg : y ∈ A.genEigenspace (a:ℂ) ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker]
    change (B^2) y = 0
    rw [sq,Module.End.mul_apply,hy,hx]
  rw [hh.genEigenspace_eq_eigenspace _ (by simp),Module.End.mem_eigenspace_iff] at hg
  exact hn (hy.symm.trans (sub_eq_zero.mpr hg))

theorem jordanTop_injective (n : ℕ) :
    Function.Injective (fun y : ℤ × ℤ × (Fin (n+2) → Fin n → ℤ) =>
      jordanTop y.1 y.2.1 y.2.2) := by
  rintro ⟨a,b,M⟩ ⟨c,d,N⟩ h
  have ha := congrArg (fun A => A 0 0) h
  have hb := congrArg (fun A => A 0 1) h
  simp [jordanTop] at ha
  simp at hb
  have hm : M = N := by
    funext i j
    have hh := congrArg (fun A => A i j.succ.succ) h
    simpa [jordanTop] using hh
  simp [ha,hb,hm]

end
end Matrices.Prescribed
namespace Matrices.Prescribed
open Matrix Module Finset
noncomputable section

theorem jordanTop_lower (n : ℕ) {T : ℝ} (ht : 2 ≤ T) :
    (T/2)^(n*(n+2)+2) ≤ ((boxWith (n+2) T defective).card:ℝ) := by
  let S := Icc (1:ℤ) ⌊T⌋
  have hp : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc : T/2 ≤ (S.card:ℝ) := by
    rw [show S = Icc (1:ℤ) ⌊T⌋ from rfl,Int.card_Icc,add_sub_cancel_right,← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg hp]
    linarith [Int.lt_floor_add_one T]
  have hb (a : ℤ) (ha : a ∈ S) : |(a:ℝ)| ≤ T := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    rw [abs_of_nonneg (by exact_mod_cast (show (0:ℤ) ≤ a by omega))]
    exact Int.le_floor.mp hu
  let D := S ×ˢ (S ×ˢ (Fintype.piFinset fun _ : Fin (n+2) =>
    Fintype.piFinset fun _ : Fin n => S))
  have hd : D.card = S.card^(n*(n+2)+2) := by
    simp only [D,card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      ← pow_mul,pow_add]
    ring
  refine (pow_le_pow_left₀ (by linarith) hc _).trans ?_
  rw [← Nat.cast_pow,← hd]
  refine Nat.cast_le.mpr (card_le_card_of_injOn _ ?_ (jordanTop_injective n).injOn)
  rintro ⟨a,b,M⟩ h
  obtain ⟨ha,hb',hM⟩ := show a ∈ S ∧ b ∈ S ∧
      M ∈ (Fintype.piFinset fun _ : Fin (n+2) => Fintype.piFinset fun _ : Fin n => S) by
    simpa only [Finset.mem_coe,D,mem_product] using h
  refine mem_boxWith.mpr ⟨?_,jordanTop_defective a b M (by have := (mem_Icc.mp hb').1;omega)⟩
  intro i j
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun k => ?_) l) j
  · simp only [jordanTop,of_apply,Fin.cases_zero]
    split
    · exact hb _ ha
    · simp;linarith
  · simp only [jordanTop,of_apply,Fin.cases_succ,Fin.cases_zero]
    split
    · exact hb _ hb'
    split
    · exact hb _ ha
    · simp;linarith
  · simpa only [jordanTop,of_apply,Fin.cases_succ] using
      hb _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hM i) k)

end
end Matrices.Prescribed
