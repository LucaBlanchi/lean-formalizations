module

public import Matrices.FlagMultiplicity
public import Matrices.UnimodularInvariant
public import Matrices.FlagKernels
public import Matrices.KernelDim

@[expose] public section


namespace Matrices
open Matrix Polynomial Submodule Module
noncomputable section

variable {r n : ℕ}

theorem prefixProduct_succ {K : Type*} [Field K] (f : Fin r → K[X]) (i : Fin r) :
    prefixProduct f (i.val+1) = prefixProduct f i.val * f i := by
  have he : (Finset.univ.filter fun j : Fin r => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j => j.val < i.val) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [prefixProduct,he,Finset.prod_insert (by simp),mul_comm]
  rfl

theorem flagKernel_step {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (A : Module.End K E) (f : Fin r → K[X]) (i : Fin r) {x : E}
    (hx : x ∈ flagKernel A f (i.val+1)) :
    aeval A (f i) x ∈ flagKernel A f i.val := by
  rw [flagKernel,LinearMap.mem_ker,prefixProduct_succ,map_mul,Module.End.mul_apply] at hx
  exact hx

private theorem intertwine_on_subspace {K E F : Type*} [Field K] [AddCommGroup E]
    [AddCommGroup F] [Module K E] [Module K F] (A : Module.End K E) (B : Module.End K F)
    (P : Submodule K E) (π : E →ₗ[K] F) (hp : ∀ x ∈ P, A x ∈ P)
    (he : ∀ x ∈ P, π (A x) = B (π x)) (f : K[X]) {x : E} (hx : x ∈ P) :
    π (aeval A f x) = aeval B f (π x) := by
  induction f using Polynomial.induction_on' with
  | add p q h₁ h₂ =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h₁,h₂]
  | monomial n c =>
    have hn : π ((A ^ n) x) = (B ^ n) (π x) := by
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,pow_succ,Module.End.mul_apply,Module.End.mul_apply,ih (hp x hx), he x hx]
    simp [aeval_monomial,Algebra.algebraMap_eq_smul_one,hn]

def flagLevel (m : Fin r → ℕ) (j : Fin (∑ i, m i)) : Fin r := ((orderedBlockIndex m).symm j).1

def HasFlagColumns (m : Fin r → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → Submodule ℚ (Fin (∑ i, m i) → ℚ)) : Prop :=
  ∀ i : Fin (r+1), span ℚ ((fun j k => (γ k j : ℚ)) ''
    {j | (flagLevel m j).val < i.val}) = W i.val

variable (m : Fin r → ℕ) (A : OrderedSquare m ℤ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (f : Fin r → ℚ[X])

theorem flag_diagonal_dvd (hs : HasFlagColumns m γ
    (flagKernel (A.map (Int.castRingHom ℚ)).toLin' f)) (i : Fin r) :
    let M := (γ⁻¹).val * A * γ.val
    let B := ((flagBlockData m M).1 i).map (Int.castRingHom ℚ)
    B.charpoly ∣ (f i) ^ m i := by
  intro M B
  let e := orderedBlockIndex m
  let a := (A.map (Int.castRingHom ℚ)).toLin'
  let W := flagKernel a f
  let c := fun j k => (γ k j : ℚ)
  let π : (Fin (∑ i, m i) → ℚ) →ₗ[ℚ] (Fin (m i) → ℚ) :=
    LinearMap.pi fun b => (LinearMap.proj (e ⟨i,b⟩)).comp ((γ⁻¹).val.map (Int.castRingHom ℚ)).toLin'
  have hc (j) (b : Fin (m i)) : π (c j) b = if e ⟨i,b⟩ = j then 1 else 0 := by
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec _ (γ.val.col j)) (e ⟨i,b⟩) = _
    rw [← castRatVec_mulVec]
    change (((γ⁻¹).val * γ.val) (e ⟨i,b⟩) j : ℚ) = _
    simp [Matrix.one_apply]
  have h0 : W i.val ≤ LinearMap.ker π := by
    rw [show W i.val = _ from (hs i.castSucc).symm]
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change π (c j) = 0
    funext b
    rw [hc, ite_eq_right]
    · rfl
    · intro he
      subst j
      simp [flagLevel,e] at hj
  have h1 (j : Fin (m i)) : π (c (e ⟨i,j⟩)) = Pi.basisFun ℚ (Fin (m i)) j := by
    ext b
    simp [hc,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  have h2 (j : Fin (m i)) : π (a (c (e ⟨i,j⟩))) = B.toLin' (π (c (e ⟨i,j⟩))) := by
    rw [h1,Pi.basisFun_apply, Matrix.toLin'_apply B, mulVec_single_one]
    ext b
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
      (A.map (Int.castRingHom ℚ) *ᵥ castRatVec _ (γ.val.col (e ⟨i,j⟩)))) (e ⟨i,b⟩) = _
    rw [← castRatVec_mulVec,← castRatVec_mulVec]
    change (((γ⁻¹).val * (A * γ.val)) (e ⟨i,b⟩) (e ⟨i,j⟩) : ℚ) =
      (((γ⁻¹).val * A * γ.val) (e ⟨i,b⟩) (e ⟨i,j⟩) : ℚ)
    rw [Matrix.mul_assoc]
  have hi : ∀ x ∈ W (i.val+1), π (a x) = B.toLin' (π x) := by
    intro x hx
    rw [show W (i.val+1) = _ from (hs i.succ).symm] at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | smul t x _ h => simp only [map_smul,h]
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      obtain ⟨⟨k,b⟩,rfl⟩ := e.surjective j
      have hk : k.val < i.val+1 := by simpa [flagLevel,e] using hj
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with he|he
      · obtain rfl := Fin.ext he
        exact h2 b
      · have hm : c (e ⟨k,b⟩) ∈ W i.val := by
          rw [show W i.val = _ from (hs i.castSucc).symm]
          exact subset_span ⟨_,by simpa [flagLevel,e] using he,rfl⟩
        have h₁ := LinearMap.mem_ker.mp (h0 hm)
        have h₂ := LinearMap.mem_ker.mp (h0 (flagKernel_invariant a f _ hm))
        exact h₂.trans ((congrArg B.toLin' h₁).trans (map_zero _)).symm
  have hz : aeval B.toLin' (f i) = 0 := by
    apply (Pi.basisFun ℚ (Fin (m i))).ext
    intro j
    have hm : c (e ⟨i,j⟩) ∈ W (i.val+1) := by
      rw [show W (i.val+1) = _ from (hs i.succ).symm]
      exact subset_span ⟨_,by simp [flagLevel,e],rfl⟩
    rw [← h1, ← intertwine_on_subspace a B.toLin' (W (i.val+1)) π
      (fun _ hx => flagKernel_invariant a f _ hx) hi (f i) hm]
    exact LinearMap.mem_ker.mp (h0 (flagKernel_step a f i hm))
  simpa only [Matrix.charpoly_toLin',Module.finrank_pi, Fintype.card_fin] using
    charpoly_dvd_pow_of_annihilated hz

theorem flag_coprime_conjugate (hs : HasFlagColumns m γ
    (flagKernel (A.map (Int.castRingHom ℚ)).toLin' f))
    (hc : Pairwise fun i j => IsCoprime (f i) (f j)) :
    validFlagData m ((γ⁻¹).val * A * γ.val) := by
  constructor
  · have hz := adapted_conjugate_zero (fun i : Fin (r+1) =>
      flagKernel (A.map (Int.castRingHom ℚ)).toLin' f i.val) A γ (flagLevel m) hs
      (fun _ => map_le_iff_le_comap.mpr fun _ hx => flagKernel_invariant _ _ _ hx)
    intro i j h
    ext a b
    exact hz (orderedBlockIndex m ⟨i,a⟩) (orderedBlockIndex m ⟨j,b⟩)
      (by simpa [flagLevel] using h)
  · intro i j h
    exact ((hc h.ne).pow.of_isCoprime_of_dvd_left
      (flag_diagonal_dvd m A γ f hs i)).of_isCoprime_of_dvd_right
      (flag_diagonal_dvd m A γ f hs j)

end
end Matrices
