module

public import Matrices.IntegralFrobenius

@[expose] public section

open NumberField Polynomial
namespace Matrices

variable {K : Type*} [Field K]
theorem integral_split_roots (f : ℤ[X]) (hf : f.Monic)
    (hs : (f.map (algebraMap ℤ K)).Splits) :
    (f.map (algebraMap ℤ (𝓞 K))).roots.card = f.natDegree := by
  classical
  let i := algebraMap (𝓞 K) K
  have he : (f.map (algebraMap ℤ (𝓞 K))).map i = f.map (algebraMap ℤ K) := by
    rw [map_map, IsScalarTower.algebraMap_eq ℤ (𝓞 K) K]
  have h := filter_roots_map_range_eq_map_roots (f := i)
    RingOfIntegers.coe_injective (f.map (algebraMap ℤ (𝓞 K)))
  rw [he, Multiset.filter_eq_self.mpr] at h
  · simpa only [Multiset.card_map, ← hs.natDegree_eq_card_roots,
      hf.natDegree_map] using congrArg Multiset.card h.symm
  · intro x hx
    have hr : IsIntegral ℤ x := ⟨f, hf, by
      rw [← eval_map]
      exact (mem_roots (hf.map _).ne_zero).mp hx⟩
    exact ⟨⟨x,hr⟩, rfl⟩

theorem frobenius_labels [NumberField K] {ι : Type*} [Fintype ι] (f : ℤ[X]) (hf : f.Monic)
    (hd : f.natDegree = Fintype.card ι) (hs : (f.map (algebraMap ℤ K)).Splits)
    {p : ℕ} [Fact p.Prime] (ρ : 𝓞 K →+* AlgebraicClosure (ZMod p)) (g : Gal(K/ℚ))
    (hg : ∀ x, ρ (g • x) = ρ x ^ p)
    (σ : Equiv.Perm ι) (v : ι → AlgebraicClosure (ZMod p)) (hv : Function.Injective v)
    (hr : ∀ i, aeval (v i) f = 0) (hσ : ∀ i, v (σ i) = v i ^ p) :
    ∃ a : ι → 𝓞 K, Function.Injective a ∧ (∀ i, aeval (a i) f = 0) ∧
      (∀ i, ρ (a i) = v i) ∧ (∀ i, g • a i = a (σ i)) := by
  classical
  let F := f.map (algebraMap ℤ (𝓞 K))
  have hc : F.roots.card = f.natDegree := integral_split_roots f hf hs
  have hm := (hf.map (algebraMap ℤ (𝓞 K))).roots_map_of_card_eq_natDegree ρ
    (hc.trans (hf.natDegree_map _).symm)
  rw [map_map, Subsingleton.elim (ρ.comp (algebraMap ℤ (𝓞 K)))
    (algebraMap ℤ (AlgebraicClosure (ZMod p)))] at hm
  have hpre (i : ι) : ∃ a ∈ F.roots, ρ a = v i := by
    apply Multiset.mem_map.mp
    rw [hm, mem_roots (hf.map _).ne_zero, IsRoot.def, eval_map]
    exact hr i
  choose a ha he using hpre
  have hinj : Function.Injective a := fun i j h => hv (by rw [← he i, ← he j, h])
  have hall (x : 𝓞 K) (hx : x ∈ F.roots) : ∃ i, a i = x := by
    have hsub : Finset.univ.image a ⊆ F.roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr (ha i)
    have hEq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← hd, ← hc]
      exact Multiset.toFinset_card_le _)
    simpa using (show x ∈ Finset.univ.image a from hEq.symm ▸ Multiset.mem_toFinset.mpr hx)
  have heval (x : 𝓞 K) : x ∈ F.roots ↔ aeval x f = 0 := by
    dsimp [F]
    rw [mem_roots (hf.map _).ne_zero, IsRoot.def, eval_map, aeval_def]
    rfl
  refine ⟨a, hinj, fun i => (heval _).mp (ha i), he, fun i => ?_⟩
  let e := MulSemiringAction.toAlgHom ℤ (𝓞 K) g
  have hx : g • a i ∈ F.roots := by
    rw [heval]
    change aeval (e (a i)) f = 0
    rw [aeval_algHom_apply, (heval _).mp (ha i), map_zero]
  obtain ⟨j,hj⟩ := hall _ hx
  have hji : j = σ i := hv (by rw [← he j, hj, hg, he, hσ])
  rw [← hj, hji]

end Matrices
