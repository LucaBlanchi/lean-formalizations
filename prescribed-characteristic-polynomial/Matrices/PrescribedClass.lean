module

public import Matrices.PrescribedResults

@[expose] public section

namespace Matrices.Prescribed
open Polynomial Module LinearMap Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {n r : ℕ} {A B : Mat n}

def RationalConjugate (A B : Mat n) :=
  ∃ e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ),e.conj A.toLin' = B.toLin'

theorem RationalConjugate.charpoly (h : RationalConjugate A B) : B.charpoly = A.charpoly := by
  obtain ⟨e,he⟩ := h
  rw [← Matrix.charpoly_toLin',← Matrix.charpoly_toLin',← he,e.charpoly_conj]

theorem RationalConjugate.ker_dim (h : RationalConjugate A B) (p : ℚ[X]) :
    finrank ℚ (ker (aeval B.toLin' p)) = finrank ℚ (ker (aeval A.toLin' p)) := by
  obtain ⟨e,he⟩ := h
  change e.conjAlgEquiv ℚ A.toLin' = B.toLin' at he
  rw [← he,aeval_algHom_apply]
  have hk : ker (e.conjAlgEquiv ℚ (aeval A.toLin' p)) =
      (ker (aeval A.toLin' p)).map e.toLinearMap := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp [LinearEquiv.conjAlgEquiv_apply]
  rw [hk]
  exact (e.submoduleMap _).finrank_eq.symm

theorem RationalConjugate.profile (h : RationalConjugate A B) (F : Factors n r) :
    F.profile B = F.profile A := by
  funext i j
  apply Nat.eq_of_mul_eq_mul_left (F.irred i).natDegree_pos
  unfold Factors.profile
  rw [primaryColumn_difference _ (F.monic i) (F.irred i),
    primaryColumn_difference _ (F.monic i) (F.irred i),h.ker_dim,h.ker_dim]

def classCount (A : Mat n) (T : ℝ) := (family .box T (RationalConjugate A)).card

theorem classCount_le (F : Factors n r) (ha : A.charpoly = F.poly) (T : ℝ) :
    classCount A T ≤ typeCount F (F.profile A) T := by
  apply Finset.card_le_card
  intro B hB
  obtain ⟨hb,h⟩ := mem_family.mp hB
  exact mem_family.mpr ⟨hb,h.charpoly.trans ha,h.profile F⟩

theorem class_bound (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (A : Mat n),
      A.charpoly = F.poly → ∀ {T : ℝ}, 2 ≤ T →
        (classCount A T : ℝ) ≤ C * T^((exponent F (F.profile A) : ℝ) + ε) := by
  obtain ⟨C,b,hC,h⟩ := type_bound n
  obtain ⟨D,hD,hsub⟩ := subpower b n he
  refine ⟨C*D,by positivity,?_⟩
  intro r F A hA T ht
  have ht' : 1 ≤ T := by linarith
  refine (Nat.cast_le.mpr (classCount_le F hA T)).trans ?_
  rcases (family .box T (fun B : Mat n => B.charpoly = F.poly ∧ F.profile B = F.profile A)).eq_empty_or_nonempty
    with hz|⟨B,hB⟩
  · rw [typeCount,hz,card_empty,Nat.cast_zero]; positivity
  obtain ⟨ha,hp,_⟩ := mem_family.mp hB
  have hu (i : Fin r) :
      0 < orderIndex (F.p i) ∧ (orderIndex (F.p i):ℝ) ≤ ((2*n+1:ℝ)*T)^(2*n*n) := by
    let : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
    obtain ⟨g,_,hg⟩ := F.remove i
    exact ⟨orderIndex_pos (F.monic i) (F.integral i),index_bound (F.monic i)
      (F.integral i) ha (by rw [hp,hg];exact dvd_mul_of_dvd_left (dvd_pow_self _ (F.pos i).ne') _) ht'⟩
  have hl := hsub ht F.size_bounds.1 (fun i => orderIndex (F.p i))
    (fun i => (hu i).1) (fun i => (hu i).2)

  refine (h F (F.profile A) ht).trans ?_
  rw [mul_assoc (C * T ^ exponent F (F.profile A)),Real.rpow_add (by positivity),
    Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*T^exponent F (F.profile A))).trans_eq
    (by ring)

end
end Matrices.Prescribed
