module

public import Matrices.Counts
public import Matrices.ShortRowSpan
public import Matrices.LineEntryData
public import Matrices.FactorCoefficientBound
public import Matrices.NoLinear
public import Matrices.HyperplaneCovolume
public import Matrices.LineSieveSplit
public import Matrices.ResidueError
public import Matrices.SectionCoset
public import Matrices.LineVolume
public import Matrices.LineSieve
public import Matrices.ShellEnvelope
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section


namespace Matrices
open Matrix Module Submodule Polynomial
noncomputable section

variable {n : ℕ}

theorem int_root_bound {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {k : ℤ}
    (hk : (A.map (Int.castRingHom ℚ)).charpoly.IsRoot (k : ℚ)) :
    |(k:ℝ)| ≤ n*T := by
  have hd : (X - C k) ∣ A.charpoly := by
    rw [← map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (monic_X_sub_C k),
      ← Matrix.charpoly_map,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact dvd_iff_isRoot.mpr hk
  have hh := factor_coefficient_choose hA (monic_X_sub_C k) hd 0
  rw [natDegree_X_sub_C] at hh
  simpa using hh

def shortEigenConstant (n : ℕ) := Real.sqrt n * (1+n)

theorem short_eigenvector {T : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {k : ℤ}
    (hk : (A.map (Int.castRingHom ℚ)).charpoly.IsRoot (k : ℚ)) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ A *ᵥ v = k • v ∧
      orthogonalLastMinimum v ≤ shortEigenConstant n * T ∧
      rationalHeight (integerHyperplane v) ≤ (shortEigenConstant n * T)^(n-1) := by
  let B := A - k • (1 : Matrix (Fin n) (Fin n) ℤ)
  let R := (1+(n:ℝ))*T
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by simp) hT
  have hb (i j) : |(B i j : ℝ)| ≤ R := by
    have hu := int_root_bound hA hk
    by_cases h : i = j
    · subst j
      change |((A i i - k • (1 : Matrix (Fin n) (Fin n) ℤ) i i : ℤ) : ℝ)| ≤ R
      simp only [Matrix.one_apply_eq,zsmul_eq_mul,mul_one,Int.cast_sub]
      exact (abs_sub _ _).trans ((add_le_add (hA i i) hu).trans_eq (by unfold R; ring))
    · have he : B i j = A i j := by
        unfold B
        rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne h,smul_zero,sub_zero]
      rw [he]
      exact (hA i j).trans (le_mul_of_one_le_left (zero_le_one.trans hT) (by simp))
  let s := Set.range B.row
  have hh : finrank ℚ (shortSpan s) ≤ n-1 := by
    have heig : Module.End.HasEigenvalue (A.map (Int.castRingHom ℚ)).toLin' (k:ℚ) := by
      rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
    obtain ⟨x,hx⟩ := heig.exists_hasEigenvector
    have he : A.map (Int.castRingHom ℚ) *ᵥ x = (k:ℚ) • x :=
      Module.End.mem_eigenspace_iff.mp hx.1
    have hker : (B.map (Int.castRingHom ℚ)) *ᵥ x = 0 := by
      have hm : B.map (Int.castRingHom ℚ) =
          A.map (Int.castRingHom ℚ) - (k:ℚ) • (1 : Mat n) := by
        ext i j
        change ((A i j - k * (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ):ℚ) =
          (A i j:ℚ) - k * (1 : Mat n) i j
        by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
      rw [hm,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,he,sub_self]
    have hne : shortSpan s ≠ ⊤ := by
      let g := dotProductBilin ℚ ℚ x
      have hu : shortSpan s ≤ LinearMap.ker g := by
        apply span_le.mpr
        rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
        change dotProduct x (castRatVec _ (B.row j)) = 0
        rw [dotProduct_comm]
        exact congrFun hker j
      intro hh
      rw [hh,top_le_iff,LinearMap.ker_eq_top] at hu
      apply hx.2
      funext i
      have hz := congrArg (fun f : (Fin n → ℚ) →ₗ[ℚ] ℚ => f (Pi.single i 1)) hu
      change dotProduct x (Pi.single i 1) = 0 at hz
      simpa using hz
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    rw [finrank_top,finrank_pi,Fintype.card_fin] at hlt
    omega
  obtain ⟨t,ht,hu,hb',hd⟩ := shortSpan_extend s (Set.finite_range _) hR
    (by rintro _ ⟨i,rfl⟩ j; exact hb i j) hh (by omega)
  obtain ⟨v,hv,he⟩ := primitive_hyperplane_of_shortSpan ht (by omega) hd
  refine ⟨v,hv,?_,?_⟩
  · have hz : B *ᵥ v = 0 := by
      funext i
      apply (mem_hyperplane_section (v := v) (B.row i)).mp
      rw [mem_rationalSection,← he]
      exact subset_span ⟨B.row i,hu (Set.mem_range_self i),rfl⟩
    unfold B at hz
    rwa [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,sub_eq_zero] at hz
  · unfold shortEigenConstant
    rw [mul_assoc]
    exact shortSpan_minimum (zero_le_one.trans hR) hb' hv hn he


theorem InRegion.short_eigenline {b : Body} {T : ℝ} (hn : 2 ≤ n) (hT : 1 ≤ T)
    {A : Mat n} (hA : InRegion b T A) {k : ℤ} (hk : A.charpoly.IsRoot (k : ℚ)) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ (integerLine v).map A.toLin' ≤ integerLine v ∧
      orthogonalLastMinimum v ≤ shortEigenConstant n * T ∧
      ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1) := by
  obtain ⟨B,hB⟩ := hA.integer_lift
  change B.map (Int.castRingHom ℚ) = A at hB
  subst A
  have hb (i j) : |(B i j:ℝ)| ≤ T := by
    obtain ⟨z,hz,hz'⟩ := hA.1 i j
    have hh : B i j = z := Int.cast_injective (α := ℚ) hz
    rwa [hh]
  obtain ⟨v,hv,he,hm,hh⟩ := short_eigenvector hn hT hb hk
  rw [hv.hyperplane_height] at hh
  exact ⟨v,hv,(hv.line_map_le B).mpr ⟨k,he⟩,hm,hh⟩

end
end Matrices

namespace Matrices
open Matrix Module Submodule Polynomial Finset
noncomputable section

variable {n : ℕ}

theorem PrimitiveVector.line_eq_pm {v w : Fin n → ℤ} (hv : PrimitiveVector v)
    (hw : PrimitiveVector w) (h : integerLine v = integerLine w) :
    w = v ∨ w = -v := by
  have hh : castRatVec (Fin n) w ∈ integerLine v := by rw [h]; exact mem_span_singleton_self _
  obtain ⟨q,hq⟩ := mem_span_singleton.mp hh
  obtain ⟨m,_,hm⟩ := hv.integral_multiple w hq
  obtain ⟨u,hu⟩ := hw
  have he : m * (∑ i,u i*v i) = 1 := by
    rw [Finset.mul_sum,← hu,hm]
    apply Finset.sum_congr rfl
    intro i _
    change m * (u i * v i) = u i * (m * v i)
    ring
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with hm'|hm' <;> simp [hm,hm']

theorem integerLine_neg (v : Fin n → ℤ) : integerLine (-v) = integerLine v := by
  rw [integerLine,integerLine,map_neg,← neg_one_smul ℚ (castRatVec _ v),span_singleton_smul_eq (by simp)]

theorem integerHyperplane_neg (v : Fin n → ℤ) : integerHyperplane (-v) = integerHyperplane v := by
  ext x
  simp [mem_integerHyperplane,Finset.sum_neg_distrib]

theorem intVector_finite (n : ℕ) (R : ℝ) :
    {v : Fin n → ℤ | ‖euclideanIntVector v‖ ≤ R}.Finite := by
  have h : (Set.univ.pi (fun _ : Fin n => Set.Icc (-⌊R⌋) ⌊R⌋)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  apply h.subset
  intro v hv i _
  have hm := PiLp.norm_apply_le (euclideanIntVector v) i
  rw [Real.norm_eq_abs,show euclideanIntVector v i = (v i : ℝ) from castRealVec_apply v i] at hm
  have hu := hm.trans (show ‖euclideanIntVector v‖ ≤ R from hv)
  exact ⟨by rw [_root_.neg_le,Int.le_floor,Int.cast_neg]; exact (neg_le_abs _).trans hu,
    Int.le_floor.mpr ((le_abs_self _).trans hu)⟩

def lineCutoffVectors (n : ℕ) (T : ℝ) : Finset (Fin n → ℤ) :=
  ((intVector_finite n ((shortEigenConstant n * T)^(n-1))).subset
    (show {v : Fin n → ℤ | PrimitiveVector v ∧ orthogonalLastMinimum v ≤ shortEigenConstant n*T ∧
        ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1)} ⊆ _ from
      fun _ h => h.2.2)).toFinset

@[simp] theorem mem_lineCutoffVectors {T : ℝ} {v : Fin n → ℤ} :
    v ∈ lineCutoffVectors n T ↔ PrimitiveVector v ∧ orthogonalLastMinimum v ≤ shortEigenConstant n*T ∧
        ‖euclideanIntVector v‖ ≤ (shortEigenConstant n * T)^(n-1) := Set.Finite.mem_toFinset _

def linePres (v : Fin n → ℤ) (A : Mat n) : Prop :=
  (integerLine v).map A.toLin' ≤ integerLine v

theorem linePres.eigen {b : Body} {T : ℝ} {A : Mat n} (ha : InRegion b T A)
    {v : Fin n → ℤ} (hv : PrimitiveVector v) (h : linePres v A) :
    ∃ k : ℤ,A.charpoly.IsRoot (k : ℚ) := by
  have hx : castRatVec (Fin n) v ≠ 0 :=
    fun he => hv.ne_zero (castRatVec_injective (he.trans (map_zero _).symm))
  have hm : A.toLin' (castRatVec _ v) ∈ integerLine v := h ⟨_,mem_span_singleton_self _,rfl⟩
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  have hy : Module.End.HasEigenvector A.toLin' c (castRatVec _ v) :=
    ⟨Module.End.mem_eigenspace_iff.mpr hc.symm,hx⟩
  have he : Module.End.HasEigenvalue A.toLin' c := (Submodule.ne_bot_iff _).mpr ⟨_,hy⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin'] at he
  obtain ⟨k,rfl⟩ := ha.integer_of_charpoly_root he
  exact ⟨k,he⟩

def lineFamily (b : Body) (T : ℝ) (v : Fin n → ℤ) (P : Mat n → Prop) : Finset (Mat n) :=
  family b T fun A => linePres v A ∧ P A

def eigenFamily (n : ℕ) (b : Body) (T : ℝ) :=
  family b T (fun A : Mat n => ∃ k : ℤ,A.charpoly.IsRoot (k:ℚ))

open scoped Classical in
def lineFiber (T : ℝ) (A : Mat n) := (lineCutoffVectors n T).filter (fun v => linePres v A)

open scoped Classical in
theorem lineFamily_sum (b : Body) (T : ℝ) (P : Mat n → Prop) :
    ∑ v ∈ lineCutoffVectors n T,(lineFamily b T v P).card =
      ∑ A ∈ eigenFamily n b T,if P A then (lineFiber T A).card else 0 := by
  classical
  have he (v : Fin n → ℤ) (hv : v ∈ lineCutoffVectors n T) :
      lineFamily b T v P = (eigenFamily n b T).filter fun A => linePres v A ∧ P A := by
    ext A
    simp only [lineFamily,eigenFamily,mem_family,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.eigen h.1 (mem_lineCutoffVectors.mp hv).1⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  calc
    _ = ∑ v ∈ lineCutoffVectors n T,∑ A ∈ eigenFamily n b T,
          if linePres v A ∧ P A then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [he v hv,← Finset.sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      by_cases h : P A
      · simp only [h,and_true,ite_true,← Finset.sum_filter]
        simp [lineFiber]
      · simp [h]

theorem lineFiber_card {T : ℝ} (hn : 3 ≤ n) (hT : 1 ≤ T)
    {b : Body} {A : Mat n} (ha : A ∈ eigenFamily n b T) :
    2 ≤ (lineFiber T A).card ∧ (FullLineGalois n A.charpoly → (lineFiber T A).card = 2) := by
  classical
  obtain ⟨ha,k,hk⟩ := mem_family.mp ha
  obtain ⟨v,hv,he,hm,hl⟩ := ha.short_eigenline (by omega) hT hk
  have hne : v ≠ -v := by
    intro hh
    apply hv.ne_zero
    funext i
    have h : v i = -v i := congrFun hh i
    change v i = 0
    omega
  have hsub : ({v,-v} : Finset _) ⊆ lineFiber T A := by
    have hv' : v ∈ lineFiber T A := mem_filter.mpr ⟨mem_lineCutoffVectors.mpr ⟨hv,hm,hl⟩,he⟩
    have hn' : -v ∈ lineFiber T A := by
      apply mem_filter.mpr
      refine ⟨mem_lineCutoffVectors.mpr ⟨hv.neg,?_,?_⟩,?_⟩
      · rw [orthogonalLastMinimum,integerHyperplane_neg]; exact hm
      · simpa only [euclideanIntVector,map_neg,norm_neg] using hl
      · simpa only [linePres,integerLine_neg] using he
    exact insert_subset hv' (singleton_subset_iff.mpr hn')
  have hc : ({v,-v} : Finset _).card = 2 := by simp [hne]
  refine ⟨hc.symm.trans_le (card_le_card hsub),fun hg => ?_⟩
  have hr {u : Fin n → ℤ} (hu : PrimitiveVector u) : finrank ℚ (integerLine u) = 1 :=
    finrank_span_singleton (fun h => hu.ne_zero (castRatVec_injective (h.trans (map_zero _).symm)))
  have heq : lineFiber T A = {v,-v} := by
    apply Finset.Subset.antisymm _ hsub
    intro w hw
    obtain ⟨hw',hw''⟩ := mem_filter.mp hw
    have hp := (mem_lineCutoffVectors.mp hw').1
    have hl := (hg.unique_line hn).unique (y₁ := integerLine v) (y₂ := integerLine w)
      ⟨hr hv,he⟩ ⟨hr hp,hw''⟩
    simpa using hv.line_eq_pm hp hl
  rwa [heq]

theorem eigenvalue_sandwich (b : Body) {T : ℝ} (hn : 3 ≤ n) (hT : 1 ≤ T) :
    let I := ∑ v ∈ lineCutoffVectors n T,(lineFamily b T v (fun _ => True)).card
    let B := ∑ v ∈ lineCutoffVectors n T,
      (lineFamily b T v (fun A => ¬FullLineGalois n A.charpoly)).card
    2 * eigenvalueCount n b T ≤ I ∧ I ≤ 2 * eigenvalueCount n b T + B := by
  classical
  dsimp only
  rw [lineFamily_sum,lineFamily_sum]
  simp only [ite_true]
  have hh : 2 * eigenvalueCount n b T = ∑ _A ∈ eigenFamily n b T,2 := by
    simp [eigenvalueCount,eigenFamily,mul_comm]
  rw [hh,← Finset.sum_add_distrib]
  refine ⟨sum_le_sum (fun _ ha => (lineFiber_card hn hT ha).1),sum_le_sum ?_⟩
  intro A ha
  by_cases hg : FullLineGalois n A.charpoly
  · simp [hg,(lineFiber_card hn hT ha).2 hg]
  · simp [hg]

end
end Matrices

namespace Matrices
open Matrix Module Submodule Polynomial Finset Real
noncomputable section

variable {n : ℕ}

def lineFamilyZ (b : Body) (T : ℝ) (P : Mat n → Prop) (v : Fin n → ℤ) :=
  {A : Matrix (Fin n) (Fin n) ℤ | A.map (Int.castRingHom ℚ) ∈ lineFamily b T v P}

theorem mem_lineFamilyZ {b : Body} {T : ℝ} {P : Mat n → Prop} {v : Fin n → ℤ}
    (hv : PrimitiveVector v) {A : Matrix (Fin n) (Fin n) ℤ} :
    A ∈ lineFamilyZ b T P v ↔ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      (∃ k : ℤ,A *ᵥ v = k • v) ∧ P (A.map (Int.castRingHom ℚ)) := by
  rw [← hv.line_map_le]
  exact mem_family

theorem lineFamilyZ_card (b : Body) (T : ℝ) (P : Mat n → Prop) (v : Fin n → ℤ) :
    (lineFamilyZ b T P v).ncard = (lineFamily b T v P).card := by
  let f (A : Matrix (Fin n) (Fin n) ℤ) := A.map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro A B he
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Mat n => M i j) he)
  have he : f '' lineFamilyZ b T P v = (lineFamily b T v P : Set (Mat n)) := by
    ext A
    constructor
    · rintro ⟨_,h,rfl⟩; exact h
    · intro h
      obtain ⟨B,hB⟩ := (mem_family.mp h).1.integer_lift
      change f B = A at hB
      exact ⟨B,show f B ∈ lineFamily b T v P from hB.symm ▸ h,hB⟩
  rw [← Set.ncard_image_of_injective _ hi,he,Set.ncard_coe_finset]

theorem lineFamilyZ_frob {b : Body} {T : ℝ} (ht : 0 ≤ T) {P : Mat n → Prop} {v : Fin n → ℤ}
    (hv : PrimitiveVector v) {A : Matrix (Fin n) (Fin n) ℤ} (ha : A ∈ lineFamilyZ b T P v) :
    frob (A.map (Int.castRingHom ℝ)) ≤ n*T := by
  have hh := (mem_lineFamilyZ hv).mp ha
  have he (i j) : |(A.map (Int.castRingHom ℝ)) i j| ≤ T := by
    obtain ⟨z,hz,hz'⟩ := hh.1.1 i j
    have hu : A i j = z := Int.cast_injective (α := ℚ) hz
    exact (show |(A i j : ℝ)| ≤ T by rwa [hu])
  simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using frob_le_of_entries ht he

theorem lineFamily_shell_count {T R Y C : ℝ} (hn : 2 ≤ n) (hC : 0 ≤ C)
    (ht : 0 ≤ T) (hr : 0 < R) (V : Finset (Fin n → ℤ)) (hcard : (V.card:ℝ) ≤ R^n*Y)
    (hv : ∀ v ∈ V,PrimitiveVector v) (hV : ∀ v ∈ V,R ≤ ‖euclideanIntVector v‖)
    (hM : ∀ v ∈ V,orthogonalLastMinimum v ≤ C*T)
    (b : Body) (P : Mat n → Prop) :
    (∑ v ∈ V, ((lineFamily b T v P).card : ℝ)) ≤
      lineMatrixCost n C * ((n:ℝ)*T)^(n^2-n+1) * Y := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hM' (v) (h : v ∈ V) := (hM v h).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht hn') hC)
  simp_rw [← lineFamilyZ_card]
  exact line_shell_count hn hC (by positivity) hr V hcard hv hV hM' (lineFamilyZ b T P)
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.1)
    (fun v h _ ha => lineFamilyZ_frob ht (hv v h) ha)

end
end Matrices
namespace Matrices
open Matrix Module Submodule Polynomial Finset Real
noncomputable section

def badLineFamily (b : Body) (T : ℝ) {n : ℕ} (v : Fin n → ℤ) :=
  lineFamily b T v (fun A => ¬FullLineGalois n A.charpoly)

theorem badLineFamily_shell_split {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ*S ≤ T →
      lineThreshold n ≤ log S →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ C*T) →
      ∀ b : Body,
      (∑ v ∈ V, ((badLineFamily b T v).card : ℝ)) ≤
        5^n * lineSieveCost n * ((n:ℝ)*T)^(n^2-n+1) * exp (-c * sqrt (log S)) +
        lineMatrixCost n C * ((n:ℝ)*T)^(n^2-n+1) *
          ((V.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)).card / R^n : ℝ) := by
  obtain ⟨c,hc,h⟩ := bad_line_shell_split hn hC
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl V hv hV hM b => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht' := (mul_nonneg hρ hS.le).trans ht
  have hu := le_mul_of_one_le_left ht' hn'
  have hM' (v) (h : v ∈ V) := (hM v h).trans (mul_le_mul_of_nonneg_left hu hC)
  unfold badLineFamily
  simp_rw [← lineFamilyZ_card]
  exact h hS hρ hR (ht.trans hu) hl V hv hV hM' (lineFamilyZ b T (fun A => ¬FullLineGalois n A.charpoly))
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.1)
    (fun v h _ ha => lineFamilyZ_frob ht' (hv v h) ha)
    (fun v h _ ha => ((mem_lineFamilyZ (hv v h)).mp ha).2.2)

end
end Matrices
namespace Matrices
open Matrix Submodule
noncomputable section

theorem flagLevel_line {m : Fin 2 → ℕ} (hm : m 0 = 1) :
    flagLevel m = lineLevel (∑ i,m i) := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ((flagLevel_fiber m 0).trans hm)
  have he (j) : flagLevel m j = 0 ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  have hn : 0 < ∑ i,m i := by rw [Fin.sum_univ_two,hm];omega
  let k : Fin (∑ i,m i) := ⟨0,hn⟩
  have hki : k = i := (he k).mp (le_antisymm ((flagLevel_mono m
    (show k ≤ i from Nat.zero_le _)).trans_eq ((he i).mpr rfl)) (Fin.zero_le _))
  subst i
  funext j
  unfold lineLevel
  split
  · rename_i h; exact (he j).mpr (Fin.ext h)
  · rename_i h
    have hu : flagLevel m j ≠ 0 := mt (he j).mp (fun hj => h (congrArg Fin.val hj))
    omega

end
end Matrices

namespace Matrices

theorem line_cell_error {d : ℕ} (hd : 0 < d) {r V T H N : ℝ} (hr : 0 ≤ r)
    (hv : 0 ≤ V) (ht : 0 < T) (hh : 0 < H) (hn : 0 ≤ N)
    (hl : r ≤ T → (T-r)^d * V ≤ N*H) (hu : N*H ≤ (T+2*r)^d * V) :
    |N - T^d * V / H| ≤ ((2*r*d) * (T+2*r)^(d-1)) * V / H := by
  let L := max 0 (T-r)
  have hlo : L^d * V ≤ N*H := by
    rcases le_total r T with h|h
    · simpa only [L,max_eq_right (sub_nonneg.mpr h)] using hl h
    · rw [show L = 0 from max_eq_left (sub_nonpos.mpr h),zero_pow hd.ne',zero_mul]
      exact mul_nonneg hn hh.le
  have he (x : ℝ) (hx : 0 ≤ x) (hb : |x-T| ≤ 2*r) :
      |x^d * V/H - T^d * V/H| ≤ ((2*r*d) * (T+2*r)^(d-1)) * V / H := by
    have hm : max |x| |T| ≤ T + 2*r := by
      rw [abs_of_nonneg hx,abs_of_pos ht,max_le_iff]
      constructor <;> linarith [(abs_le.mp hb).2]
    rw [← sub_div,← sub_mul,abs_div,abs_of_pos hh,abs_mul,abs_of_nonneg hv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((abs_pow_sub_pow_le x T d).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
        (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity))) hv) hh.le
  have hx : |L-T| ≤ 2*r := by
    have h₁ : T-r ≤ L := le_max_right _ _
    have h₂ : L ≤ T := max_le ht.le (sub_le_self _ hr)
    rw [abs_le]
    constructor <;> linarith
  have hy : |(T+2*r)-T| ≤ 2*r := by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact abs_le.mpr ⟨(abs_le.mp (he L (le_max_left _ _) hx)).1.trans
    (sub_le_sub ((div_le_iff₀ hh).mpr hlo) le_rfl),
    (sub_le_sub ((le_div_iff₀ hh).mpr hu) le_rfl).trans
      (abs_le.mp (he (T+2*r) (by positivity) hy)).2⟩

end Matrices

namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

variable {n : ℕ}

theorem lineFamily_chart_card (l : Fin n → Fin 2) (γ : GL (Fin n) ℤ)
    (v : Fin n → ℤ) (hv : PrimitiveVector v)
    (hγ : ∀ A : Matrix (Fin n) (Fin n) ℤ,
      (∃ m : ℤ,A *ᵥ v = m • v) ↔ ∀ i j,l j < l i → ((γ⁻¹).val * A * γ.val) i j = 0)
    (b : Body) (T : ℝ) :
    (sectionCosetSet l γ b T 0 1).ncard = (lineFamily b T v (fun _ => True)).card := by
  let f (z : FlagEntry l → ℤ) := (flagIntMatrix l γ z).map (Int.castRingHom ℚ)
  have hi : Function.Injective f := by
    intro x y he
    apply flagIntMatrix_injective l γ
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M : Mat n => M i j) he)
  have hu : f '' sectionCosetSet l γ b T 0 1 =
      (lineFamily b T v (fun _ => True) : Set (Mat n)) := by
    ext A
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine mem_family.mpr ⟨?_,(hv.line_map_le _).mpr ((hγ _).mpr ?_),trivial⟩
      · simpa only [sectionCosetSet,Set.mem_ofPred_eq,one_smul,zero_add] using hz
      · intro i j hij
        simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
        simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
        simp [entryMat,hij.not_ge]
    · intro h
      obtain ⟨ha,hv',_⟩ := mem_family.mp h
      obtain ⟨Y,hY⟩ := ha.integer_lift
      change Y.map (Int.castRingHom ℚ) = A at hY
      subst A
      have hh := flagIntMatrix_conjugatedEntry l γ Y ((hγ Y).mp ((hv.line_map_le Y).mp hv'))
      exact ⟨conjugatedEntry l γ Y,by simpa only [sectionCosetSet,Set.mem_ofPred_eq,one_smul,zero_add,hh]
        using ha,by unfold f; rw [hh]⟩
  rw [← Set.ncard_image_of_injective _ hi,hu,Set.ncard_coe_finset]

theorem lineFamily_mono (b : Body) (v : Fin n → ℤ) {S T : ℝ} (hs : 0 ≤ S) (hst : S ≤ T) :
    (lineFamily b S v (fun _ => True)).card ≤ (lineFamily b T v (fun _ => True)).card := by
  apply Finset.card_le_card
  intro A h
  obtain ⟨ha,hv⟩ := mem_family.mp h
  refine mem_family.mpr ⟨⟨?_,fun hb => (ha.2 hb).trans (pow_le_pow_left₀ hs hst 2)⟩,hv⟩
  intro i j
  obtain ⟨z,hz,hh⟩ := ha.1 i j
  exact ⟨z,hz,hh.trans hst⟩

end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

theorem single_line_estimate {n : ℕ} (hn : 2 ≤ n) (m : Fin 2 → ℕ)
    (hm : m 0 = 1) (hs : ∑ i,m i = n)
    (v : Fin n → ℤ) (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T) :
    let D : ℕ := n^2-n+1
    let V := lineVolume b v
    let H := ‖euclideanIntVector v‖^n
    let N := ((lineFamily b T v (fun _ => True)).card : ℝ)
    let r := lineCellFactor n * orthogonalLastMinimum v
    |N - T^D * V / H| ≤ ((2*r*D) * (T+2*r)^(D-1)) * V / H := by
  subst n
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => integerLine v
  obtain ⟨γ,hγ,ha⟩ := line_flag_coordinates m hm hv
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hn' : 1 + m 1 = ∑ i,m i := by rw [Fin.sum_univ_two,hm]
  have hdet : |LinearMap.det A.toEuclideanLin| = ‖euclideanIntVector v‖^(∑ i,m i) := by
    rw [toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    apply (flagEntry_chain_det m γ (flagExtension F) hγ).trans
    rw [chainHeight,Fintype.prod_unique]
    change rationalHeight (flagExtension F (Fin.succ (0:Fin 1)).val) ^ (m 0 + m 1) = _
    rw [flagExtension_inner,show F 0 = integerLine v by rfl,hv.line_height,hm,hn']
  have hp : 0 < ‖euclideanIntVector v‖ := (rationalHeight_pos _).trans_eq hv.line_height
  have hu := abs_ne_zero.mp (hdet.trans_ne (pow_pos hp _).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hu).toContinuousLinearEquiv
  have he (z) : ‖e (intPoint z)‖ =
      frob ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℝ)) :=
    (flagIntMatrix_norm (flagLevel_mono m) γ z).symm
  have hr := line_entry_radius hn hv _ γ ha e he
  rw [line_entry_card m hm] at hr
  have hw : span ℚ ((fun j k => (γ k j : ℚ)) '' {j | flagLevel m j = 0}) = integerLine v := by
    have hh := hγ (Fin.succ (0:Fin 1)).castSucc
    have hs' : {j | (flagLevel m j).val < (Fin.succ (0:Fin 1)).castSucc.val} =
        {j | flagLevel m j = 0} := by
      ext j
      change (flagLevel m j).val < 1 ↔ flagLevel m j = 0
      omega
    rw [hs'] at hh
    exact hh.trans (flagExtension_inner F 0)
  intro D V H N r
  let w := latticeCellRadius (entryLattice e)
  have hw' : 0 ≤ w := latticeCellRadius_nonneg _
  have hr' : 0 ≤ r := hw'.trans hr
  have hc : |LinearMap.det e.toLinearMap| = H := hdet
  have hv' : 0 ≤ V := sectionVolume_nonneg _ _ _
  have hx (t : ℝ) (ht' : 0 < t) (hwt : w ≤ t) :
      (t-w)^D * V ≤ ((lineFamily b t v (fun _ => True)).card : ℝ)*H ∧
      ((lineFamily b t v (fun _ => True)).card : ℝ)*H ≤ (t+w)^D * V := by
    have hu := section_coset_sandwich (flagLevel m) (flagLevel_mono m) γ (integerLine v) hw
      e rfl b 0 (q := 1) (by decide) ht' (by simpa using hwt)
    dsimp only at hu
    rw [lineFamily_chart_card _ _ _ hv ha,line_entry_card m hm,hc] at hu
    simp only [Nat.cast_one,one_mul,one_pow] at hu
    have heq : sectionVolume (flagLevel m) b (euclideanSpan (integerLine v)) = V :=
      congrArg (fun l => sectionVolume l b (euclideanSpan (integerLine v))) (flagLevel_line hm)
    rw [heq] at hu
    exact hu.2
  apply line_cell_error (by unfold D;omega) hr' hv' ht (pow_pos hp _) (Nat.cast_nonneg _)
  · intro h
    refine le_trans ?_ (hx T ht (le_trans hr h)).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_sub_left hr T) D) hv'
  · have hh := hx (T+r) (by positivity) (le_trans hr (le_add_of_nonneg_left ht.le))
    refine le_trans ?_ (hh.2.trans ?_)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (lineFamily_mono b v ht.le (le_add_of_nonneg_right hr'))) (pow_pos hp _).le
    · have hwr : w ≤ r := hr
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) D) hv'

end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

def lineErrorConstant (n : ℕ) :=
  let D : ℕ := n^2-n+1
  2*lineCellFactor n*D*(1+2*lineCellFactor n*shortEigenConstant n)^(D-1) *
    volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ))

theorem lineErrorConstant_nonneg (n : ℕ) : 0 ≤ lineErrorConstant n := by
  have := lineCellFactor_nonneg n
  unfold lineErrorConstant shortEigenConstant
  positivity

theorem lineFamily_volume_error {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T)
    (hm : orthogonalLastMinimum v ≤ shortEigenConstant n*T) :
    |((lineFamily b T v (fun _ => True)).card : ℝ) -
        T^(n^2-n+1) * lineVolume b v / ‖euclideanIntVector v‖^n| ≤
      lineErrorConstant n * T^(n^2-n) * orthogonalLastMinimum v / ‖euclideanIntVector v‖^n := by
  have hs : ∑ i,lineSizes n i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  have hh := single_line_estimate hn (lineSizes n) rfl hs v hv b ht
  have hc := lineCellFactor_nonneg n
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [hv.hyperplane_finrank];omega))
  have hk : 0 ≤ shortEigenConstant n := by unfold shortEigenConstant;positivity
  have hu : T + 2 * (lineCellFactor n * orthogonalLastMinimum v) ≤
      (1+2*lineCellFactor n*shortEigenConstant n)*T := by
    linarith [mul_le_mul_of_nonneg_left hm hc]
  have hv' : lineVolume b v ≤
      volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ)) :=
    (le_abs_self _).trans (sectionVolume_bound _ _ _)
  have he : 0 ≤ lineVolume b v := sectionVolume_nonneg _ _ _
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    hu (n^2-n)) (show 0 ≤ 2*(lineCellFactor n*orthogonalLastMinimum v)*
      ((n^2-n+1:ℕ):ℝ) by positivity)) hv' he (by positivity)).trans_eq ?_
  simp only [lineErrorConstant, Nat.add_sub_cancel]
  rw [mul_pow]
  ring

end
end Matrices

namespace Matrices
open Real Finset
noncomputable section

def lineDyadicIndex (R : ℝ) := Nat.log 2 ⌊R⌋₊

theorem lineDyadicIndex_bounds {R : ℝ} (hR : 1 ≤ R) :
    (2:ℝ)^lineDyadicIndex R ≤ R ∧ R < 2*(2:ℝ)^lineDyadicIndex R := by
  have hp : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hR
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_log_le_self 2 hp.ne')
  push_cast at h
  have he : R < (((2:ℕ)^(Nat.log 2 ⌊R⌋₊).succ : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊R⌋₊))
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_comm] at he
  exact ⟨h.trans (Nat.floor_le (zero_le_one.trans hR)),he⟩

variable {n : ℕ}

def lineShell (V : Finset (Fin n → ℤ)) (j : ℕ) :=
  V.filter fun v => lineDyadicIndex ‖euclideanIntVector v‖ = j

theorem lineShell_bounds {V : Finset (Fin n → ℤ)} (hv : ∀ v ∈ V,PrimitiveVector v)
    {j : ℕ} {v : Fin n → ℤ} (h : v ∈ lineShell V j) :
    (2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j := by
  obtain ⟨hu,rfl⟩ := mem_filter.mp h
  exact lineDyadicIndex_bounds ((one_le_rationalHeight _).trans_eq (hv v hu).line_height)

theorem lineShell_sum (V : Finset (Fin n → ℤ)) {X : ℝ}
    (hX : ∀ v ∈ V,‖euclideanIntVector v‖ ≤ X) (f : (Fin n → ℤ) → ℝ) :
    (∑ v ∈ V,f v) = ∑ j ∈ range (lineDyadicIndex X + 1),∑ v ∈ lineShell V j,f v := by
  exact (Finset.sum_fiberwise_of_maps_to (g := fun v => lineDyadicIndex ‖euclideanIntVector v‖)
    (t := range (lineDyadicIndex X + 1)) (s := V)
    (fun v h => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Nat.floor_mono (hX v h))))) f).symm

def lineRho (n j : ℕ) := ((2:ℝ)^j)^((1:ℝ)/((n-1 : ℕ):ℝ))

theorem lineRho_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Y : ℝ}, 0 < Y → ∀ {J : ℕ},(2:ℝ)^J ≤ Y^(n-1) →
      (∑ j ∈ range (J+1),lineRho n j) ≤ B*Y := by
  let d := ((n-1:ℕ):ℝ)
  let a := (2:ℝ)^((1:ℝ)/d)
  have hd : 0 < d := Nat.cast_pos.mpr (by omega)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have hp := sub_pos.mpr ha
  have he (j) : lineRho n j = a^j := by
    unfold lineRho a d
    rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  refine ⟨a/(a-1),div_pos (zero_lt_one.trans ha) hp,fun {Y} hy {J} hJ => ?_⟩
  have hh : a^J ≤ Y := by
    rw [← he,lineRho]
    refine (Real.rpow_le_rpow (by positivity) hJ (by positivity : 0 ≤ (1:ℝ)/d)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hy.le,show ((n-1:ℕ):ℝ)*(1/d)=1 by change d*(1/d)=1;field_simp,
      Real.rpow_one]
  simp_rw [he]
  rw [geom_sum_eq ha.ne',pow_succ,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith) hp.le

end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

def restoredLineCost (n : ℕ) := lineErrorConstant n +
    volume.real (closedBall (0 : SectionSpace (lineLevel n)) (n+1:ℝ))

theorem restoredLineCost_nonneg (n : ℕ) : 0 ≤ restoredLineCost n :=
  add_nonneg (lineErrorConstant_nonneg n) measureReal_nonneg

theorem one_le_shortEigenConstant {n : ℕ} (hn : 2 ≤ n) : 1 ≤ shortEigenConstant n := by
  apply one_le_mul_of_one_le_of_one_le _ (by simp)
  have hh : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh

theorem restoredLine_error {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : PrimitiveVector v) (b : Body) {T : ℝ} (ht : 0 < T) :
    |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
        ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
        T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)| ≤
      restoredLineCost n * T^(n^2-n) * orthogonalLastMinimum v / ‖euclideanIntVector v‖^n := by
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [hv.hyperplane_finrank];omega))
  have hk : 0 ≤ lineVolume b v := sectionVolume_nonneg _ _ _
  rw [← mul_div_assoc]
  split
  · rename_i h
    have hu : lineErrorConstant n ≤ restoredLineCost n := le_add_of_nonneg_right measureReal_nonneg
    exact (lineFamily_volume_error hn hv b ht h).trans (by gcongr)
  · rename_i h
    have hu : T ≤ orthogonalLastMinimum v :=
      (le_mul_of_one_le_left ht.le (one_le_shortEigenConstant hn)).trans (lt_of_not_ge h).le
    have hv' : lineVolume b v ≤ restoredLineCost n :=
      ((le_abs_self _).trans (sectionVolume_bound _ _ _)).trans
        (le_add_of_nonneg_left (lineErrorConstant_nonneg _))
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity),pow_succ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := restoredLineCost_nonneg n
    rw [mul_comm _ (lineVolume b v),← mul_assoc]
    gcongr

theorem lineShell_error {n : ℕ} (hn : 2 ≤ n) (b : Body) {T R : ℝ} (ht : 0 < T) (hr : 0 < R)
    (V : Finset (Fin n → ℤ)) (hv : ∀ v ∈ V,PrimitiveVector v)
    (hV : ∀ v ∈ V,R ≤ ‖euclideanIntVector v‖) :
    (∑ v ∈ V, |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
        ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
        T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)|) ≤
      restoredLineCost n * T^(n^2-n) * (∑ v ∈ V,orthogonalLastMinimum v) / R^n := by
  have hc := restoredLineCost_nonneg n
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun v h => (restoredLine_error hn (hv v h) b ht).trans ?_
  have hp : 0 ≤ orthogonalLastMinimum v := zero_le_one.trans
    (one_le_section_successive _ (by rw [(hv v h).hyperplane_finrank];omega))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hr.le (hV v h) n)

end
end Matrices
namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

def lineBadTotal (n : ℕ) (b : Body) (T : ℝ) :=
  ∑ v ∈ lineCutoffVectors n T,((badLineFamily b T v).card : ℝ)

def lineMainError (b : Body) (T : ℝ) {n : ℕ} (v : Fin n → ℤ) :=
  |(if orthogonalLastMinimum v ≤ shortEigenConstant n * T then
      ((lineFamily b T v (fun _ => True)).card : ℝ) else 0) -
      T^(n^2-n+1) * (lineVolume b v / ‖euclideanIntVector v‖^n)|

theorem line_total_error {n : ℕ} (hn : 3 ≤ n) (b : Body) {T : ℝ} (ht : 1 ≤ T)
    (V : Finset (Fin n → ℤ))
    (hV : ∀ v, v ∈ V ↔ PrimitiveVector v ∧ ‖euclideanIntVector v‖ ≤ (shortEigenConstant n*T)^(n-1)) :
    |2 * (eigenvalueCount n b T : ℝ) - T^(n^2-n+1) *
        (∑ v ∈ V,lineVolume b v / ‖euclideanIntVector v‖^n)| ≤
      lineBadTotal n b T + ∑ v ∈ V,lineMainError b T v := by
  classical
  let I := ∑ v ∈ lineCutoffVectors n T,((lineFamily b T v (fun _ => True)).card : ℝ)
  let N := 2 * (eigenvalueCount n b T : ℝ)
  have he : |N-I| ≤ lineBadTotal n b T := by
    obtain ⟨hl,hu⟩ := eigenvalue_sandwich b hn ht
    have hl' : N ≤ I := by unfold N I; exact_mod_cast hl
    have hu' : I ≤ N + lineBadTotal n b T := by
      unfold I N lineBadTotal badLineFamily
      exact_mod_cast hu
    rw [abs_of_nonpos (sub_nonpos.mpr hl')]
    linarith
  refine (abs_sub_le _ I _).trans (add_le_add he ?_)
  have hf : lineCutoffVectors n T =
      V.filter (fun v => orthogonalLastMinimum v ≤ shortEigenConstant n*T) := by
    ext v
    rw [mem_lineCutoffVectors,Finset.mem_filter,hV]
    tauto
  unfold I
  rw [hf,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

end
end Matrices

namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section

def lineCutoff (n : ℕ) (T : ℝ) := (shortEigenConstant n*T)^(n-1)

theorem one_le_lineCutoff {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (ht : 1 ≤ T) :
    1 ≤ lineCutoff n T :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_shortEigenConstant hn) ht)

end
end Matrices
