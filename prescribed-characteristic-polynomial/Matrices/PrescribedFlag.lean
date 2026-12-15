module

public import Matrices.PrescribedLift
public import Matrices.PrescribedHeight

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Submodule Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {n r : ℕ} (F : Factors n r) (A : Mat n)

def flagPoly (m : Fin r → ℕ) := ∏ i, F.p i ^ m i

def flag (m : Fin r → ℕ) := ker (aeval A.toLin' (F.flagPoly m))

theorem flag_height (n : ℕ) :
    ∃ c : ℕ, ∀ {r : ℕ} (F : Factors n r) {A : Mat n} {T : ℝ},
      A.charpoly = F.poly → 2 ≤ T → InRegion .box T A →
      ∀ m : Fin r → ℕ, m ≤ F.e →
      1 ≤ rationalHeight (F.flag A m) ∧ rationalHeight (F.flag A m) ≤ T^c := by
  obtain ⟨c,hc⟩ := kernel_height_bound n
  exact ⟨c,fun {_} F {_} {_} h hT hA m hm => hc hT hA
    (monic_prod_of_monic _ _ fun i _ => (F.monic i).pow _)
    (by rw [h];exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (hm i)))⟩

theorem flag_eq (m : Fin r → ℕ) :
    F.flag A m = ⨆ i, ker (aeval A.toLin' (F.p i) ^ m i) := by
  have H (s : Finset (Fin r)) :
      ker (aeval A.toLin' (∏ i ∈ s, F.p i ^ m i)) =
        ⨆ i ∈ s, ker (aeval A.toLin' (F.p i) ^ m i) := by
    induction s using Finset.induction_on with
    | empty => simp [show (1 : Module.End ℚ (Fin n → ℚ)) = LinearMap.id from rfl]
    | @insert i s hi ih =>
      have hp : IsCoprime (F.p i ^ m i) (∏ j ∈ s, F.p j ^ m j) :=
        IsCoprime.prod_right (fun j hj => ((F.coprime (show i ≠ j from
          fun h => hi (h.symm ▸ hj))).pow_right).pow_left)
      rw [prod_insert hi,← sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hp,ih,map_pow]
      rw [Finset.iSup_insert]
  simpa only [flag,flagPoly,Finset.mem_univ,iSup_pos] using H univ

abbrev Layer (i : Fin r) (j : Fin n) :=
  columnLayer (aeval A.toLin' (F.p i)) j.val

abbrev layers := (i : Fin r) → (j : Fin n) → F.Layer A i j

def assemble : F.layers A →ₗ[ℚ] (Fin n → ℚ) where
  toFun x := ∑ i : Fin r,∑ j : Fin n,columnLift (aeval A.toLin' (F.p i)) j.val (x i j)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem assemble_single (i : Fin r) (j : Fin n) (x : F.Layer A i j) :
    F.assemble A (Pi.single i (Pi.single j x)) = columnLift (aeval A.toLin' (F.p i)) j.val x := by
  change (∑ k : Fin r,∑ l : Fin n,columnLift (aeval A.toLin' (F.p k)) l.val
    ((Pi.single i (Pi.single j x) : F.layers A) k l)) = _
  rw [sum_eq_single i,Pi.single_eq_same,sum_eq_single j,Pi.single_eq_same]
  · intro l _ hl;rw [Pi.single_eq_of_ne hl,map_zero]
  · simp
  · intro k _ hk;rw [Pi.single_eq_of_ne hk];simp
  · simp

theorem flag_le (m : Fin r → ℕ) (hm : ∀ i,m i ≤ n)
    (W : Submodule ℚ (Fin n → ℚ))
    (h : ∀ i (j : Fin n),j.val < m i → ∀ x : F.Layer A i j,
      columnLift (aeval A.toLin' (F.p i)) j.val x ∈ W) :
    F.flag A m ≤ W := by
  rw [flag_eq]
  refine iSup_le fun i => ?_
  suffices ∀ d : ℕ, d ≤ m i → ker (aeval A.toLin' (F.p i) ^ d) ≤ W from this _ le_rfl
  intro d hd
  induction d with
  | zero => rw [pow_zero,show (1 : Module.End ℚ (Fin n → ℚ)) = LinearMap.id from rfl,ker_id]
            exact bot_le
  | succ d ih =>
    rw [columnLift_span]
    refine sup_le (ih (by omega)) ?_
    rintro _ ⟨x,rfl⟩
    exact h i ⟨d,hd.trans (hm i)⟩ hd x

theorem assemble_bijective (ha : A.charpoly = F.poly) :
    Function.Bijective (F.assemble A) := by
  have h : Function.Surjective (F.assemble A) := by
    apply range_eq_top.mp
    apply top_unique
    have he : F.flag A F.e = ⊤ := by
      change ker (aeval A.toLin' F.poly) = ⊤
      rw [← ha,← Matrix.charpoly_toLin',LinearMap.aeval_self_charpoly,ker_zero]
    rw [← he]
    exact F.flag_le A F.e F.size_bounds.2 (LinearMap.range (F.assemble A)) (fun i j _ x => ⟨_,F.assemble_single A i j x⟩)
  have he : finrank ℚ (F.layers A) = finrank ℚ (Fin n → ℚ) := by
    unfold layers Layer
    simp only [Module.finrank_pi_fintype,← primaryColumn_rank _ (F.monic _) (F.irred _)]
    simpa [profile] using F.weight ha
  exact ⟨(injective_iff_surjective_of_finrank_eq_finrank he).mpr h,h⟩

end
end Matrices.Prescribed.Factors
