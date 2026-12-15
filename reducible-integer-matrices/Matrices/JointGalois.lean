module

public import Matrices.FrobeniusDensity
public import Matrices.FrobeniusLabels
public import Matrices.ConjugacyDetection

@[expose] public section


open Polynomial NumberField Matrix
namespace Matrices

variable {I K : Type*} [Field K] [NumberField K] {k : I → ℕ}

/-- A labeling of all roots, with no repetitions even across different factors. -/
def DistinctRoots (f : I → ℤ[X]) (a : ∀ i, Fin (k i) → K) : Prop :=
  Function.Injective (fun x : Σ i, Fin (k i) => a x.1 x.2) ∧
  ∀ i j, aeval (a i j) (f i) = 0

/-- At one prime, all the prescribed permutations occur simultaneously. -/
theorem lift_frobenius_tuple [IsGalois ℚ K] {p : ℕ} [Fact p.Prime]
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (hs : ∀ i, ((A i).charpoly.map (algebraMap ℤ K)).Splits)
    (σ : ∀ i, Equiv.Perm (Fin (k i)))
    (h : FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    ∃ (a : ∀ i, Fin (k i) → K) (g : Gal(K/ℚ)),
      DistinctRoots (fun i => (A i).charpoly) a ∧ ∀ i j, g (a i j) = a i (σ i j) := by
  obtain ⟨v,hv,hr,ht⟩ := h
  obtain ⟨ρ,g,hg⟩ := exists_integral_frobenius K p
  have hr' (i : I) (j : Fin (k i)) : aeval (v ⟨i,j⟩) (A i).charpoly = 0 := by
    rw [aeval_eq_aeval_map (φ := Int.castRingHom (ZMod p)) (by exact Subsingleton.elim _ _),
      ← Matrix.charpoly_map]
    exact hr i j
  have hinj (i : I) : Function.Injective (fun j => v ⟨i,j⟩) :=
    fun _ _ he => by simpa using hv he
  choose a ha using fun i => frobenius_labels (A i).charpoly (A i).charpoly_monic
    (A i).charpoly_natDegree_eq_dim (hs i) ρ g hg (σ i) _ (hinj i) (hr' i) (ht i)
  refine ⟨fun i j => (a i j : K), g, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i,j⟩ ⟨l,m⟩ he
    have he' : a i j = a l m := RingOfIntegers.coe_injective he
    exact hv (((ha i).2.2.1 j).symm.trans ((congrArg ρ he').trans ((ha l).2.2.1 m)))
  · intro i j
    let e := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    change aeval (e (a i j)) (A i).charpoly = 0
    rw [aeval_algHom_apply, (ha i).2.1 j, map_zero]
  · intro i j
    exact congrArg (fun x : 𝓞 K => (x : K)) ((ha i).2.2.2 j)

/-- Permutations realized on a fixed labeling of the roots. -/
def rootAction (a : ∀ i, Fin (k i) → K) : Subgroup (∀ i, Equiv.Perm (Fin (k i))) where
  carrier := {σ | ∃ g : Gal(K/ℚ), ∀ i j, g (a i j) = a i (σ i j)}
  one_mem' := ⟨1,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ τ ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g*h,fun i j => (congrArg g (hh i j)).trans (hg i _)⟩
  inv_mem' := by
    rintro σ ⟨g,hg⟩
    refine ⟨g⁻¹, fun i j => ?_⟩
    apply g.injective
    simp [hg]

theorem root_relabel {f : I → ℤ[X]} (hd : ∀ i, (f i).natDegree = k i)
    {a b : ∀ i, Fin (k i) → K} (ha : DistinctRoots f a) (hb : DistinctRoots f b)
    (hf : ∀ i, (f i).Monic) (i : I) :
    ∃ e : Equiv.Perm (Fin (k i)), ∀ j, a i j = b i (e j) := by
  classical
  have hi : Function.Injective (a i) := fun j l h => by
    simpa using ha.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) h
  let d (j : Fin (k i)) : (f i).rootSet K :=
    ⟨b i j, (mem_rootSet_of_ne (hf i).ne_zero).mpr (hb.2 i j)⟩
  have hdi : Function.Injective d := fun j l h => by
    simpa using hb.1 (a₁ := ⟨i,j⟩) (a₂ := ⟨i,l⟩) (congrArg Subtype.val h)
  have hc : Fintype.card ((f i).rootSet K) ≤ Fintype.card (Fin (k i)) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, ← hd]
    exact (f i).ncard_rootSet_le K
  have hs : Function.Surjective d := by
    by_contra hn
    exact (Fintype.card_lt_of_injective_not_surjective d hdi hn).not_ge hc
  choose e he using fun j => hs ⟨a i j,(mem_rootSet_of_ne (hf i).ne_zero).mpr (ha.2 i j)⟩
  have he' (j) : a i j = b i (e j) := congrArg Subtype.val (he j).symm
  have hei : Function.Injective e := fun j l h => hi (by rw [he' j, he' l, h])
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hei),he'⟩

theorem full_root_action [Fintype I] [IsGalois ℚ K]
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (hs : ∀ i, ((A i).charpoly.map (algebraMap ℤ K)).Splits)
    (h : ∀ σ : ∀ i, Equiv.Perm (Fin (k i)), ∃ p : ℕ, ∃ _hp : Fact p.Prime,
      FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    ∃ a : ∀ i, Fin (k i) → K, DistinctRoots (fun i => (A i).charpoly) a ∧ rootAction a = ⊤ := by
  classical
  have hh (σ : ∀ i, Equiv.Perm (Fin (k i))) : ∃ (a : ∀ i, Fin (k i) → K) (g : Gal(K/ℚ)),
      DistinctRoots (fun i => (A i).charpoly) a ∧ ∀ i j, g (a i j) = a i (σ i j) := by
    obtain ⟨p,hp,hσ⟩ := h σ
    exact lift_frobenius_tuple A hs σ hσ
  obtain ⟨a,_,ha,_⟩ := hh 1
  refine ⟨a,ha,subgroup_eq_top_of_conjugates _ (fun σ => ?_)⟩
  obtain ⟨b,g,hb,hg⟩ := hh σ
  choose e he using root_relabel
    (fun i => (A i).charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)) ha hb
    (fun i => (A i).charpoly_monic)
  refine ⟨e,g, fun i j => ?_⟩
  rw [he, hg, he]
  simp

variable [Fintype I]

abbrev jointField (f : I → ℤ[X]) := ((∏ i, f i).map (algebraMap ℤ ℚ)).SplittingField

instance jointField_numberField (f : I → ℤ[X]) : NumberField (jointField f) where

instance jointField_galois (f : I → ℤ[X]) : IsGalois ℚ (jointField f) where

/-- The product is squarefree and the induced action in its splitting field
is the full direct product of the symmetric groups of the blocks. -/
def FullJointGalois (k : I → ℕ) (f : I → ℤ[X]) : Prop :=
  ∃ a : ∀ i, Fin (k i) → jointField f, DistinctRoots f a ∧ rootAction a = ⊤

theorem full_joint_galois_of_frobenius
    (A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℤ)
    (h : ∀ σ : ∀ i, Equiv.Perm (Fin (k i)), ∃ p : ℕ, ∃ _hp : Fact p.Prime,
      FrobeniusTuple σ (fun i => (A i).map (Int.castRingHom (ZMod p)))) :
    FullJointGalois k (fun i => (A i).charpoly) := by
  classical
  refine full_root_action A (fun i => ?_) h
  let f := ∏ j, (A j).charpoly
  have hs := Polynomial.SplittingField.splits (f.map (algebraMap ℤ ℚ))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hs
  have hf : f.Monic := monic_prod_of_monic _ _ fun j _ => (A j).charpoly_monic
  apply hs.of_dvd (hf.map _).ne_zero
  exact Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

end Matrices
