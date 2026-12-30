module
public import Proofs.Pencil.Frames
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

def badLine (l : Three K) (b : Family K r) := l ≠ 0 ∧ ¬ Small (b l)
def badPlane (n : Normal K) (b : Family K r) :=
  ∃ h : n ≠ 0, missed (restriction (plane n h) b)
def clean (b : Family K r) := ¬ (∃ l, badLine l b) ∧ ¬ ∃ n, badPlane n b

scoped instance familyFinite [Finite K] : Finite (Family K r) :=
  Finite.of_injective (fun b : Family K r => (b : Three K → Form K (Space K r)))
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem num_false {X : Type} [Finite X] {P : X → Prop} (hn : ∀ x, ¬ P x) : num P = 0 := by
  let := Fintype.ofFinite X
  simp [← sum_flag,flag,hn]

theorem line_bound [Finite K] (hr : 1 ≤ r) (hq : 4 ≤ Nat.card K) :
    (Nat.card K - 1) * num (fun b : Family K r => ∃ l, badLine l b) ≤
      4 * Nat.card (Family K r) := by
  refine projective_union badLine ?_ (fun _ _ h => h.1) ?_
  · intro l b h t
    refine ⟨smul_ne_zero t.ne_zero h.1,fun hs => h.2 ?_⟩
    rw [map_smul] at hs
    simpa [inv_smul_smul₀ t.ne_zero] using hs.scale (inv_ne_zero t.ne_zero)
  intro l
  by_cases hl : l = 0
  · rw [num_false (by simp [badLine,hl]),mul_zero]; exact Nat.zero_le _
  let f : Family K r →ₗ[K] Form K (Space K r) := LinearMap.applyₗ (R := K) l
  have hf : Function.Surjective f := by
    obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K hl
    exact fun D => ⟨g.smulRight D,by simp [f,hg]⟩
  have he := uniform f hf (fun D => ¬ Small D)
  rw [show badLine l (r := r) = (fun b => ¬ Small (f b)) by funext b; simp [badLine,hl,f]]
  rw [card_space K (Three K),show finrank K (Three K) = 3 by simp [Three]]
  apply (Nat.mul_le_mul_left_iff (Nat.card_pos (α := Form K (Space K r)))).mp
  rw [mul_left_comm _ (Nat.card K^3),he]
  have h := (losses hr hq).1
  unfold defective at h
  convert Nat.mul_le_mul_left (Nat.card (Family K r)) h using 1 <;> ring

theorem plane_bound [Finite K] (hr : 1 ≤ r) (hq : 4 ≤ Nat.card K) :
    (Nat.card K - 1) * num (fun b : Family K r => ∃ n, badPlane n b) ≤
      (2*r-2+10) * Nat.card (Family K r) := by
  let : Finite (Normal K) := Module.finite_of_finite K
  refine projective_union badPlane ?_ (fun _ _ h => h.choose) ?_
  · intro n b h t
    obtain ⟨hn,hm⟩ := h
    have hu := smul_ne_zero t.ne_zero hn
    exact ⟨hu,by rw [show plane (t.val • n) hu = plane n hn from
      Subtype.ext (LinearMap.ker_smul n t.val t.ne_zero)]; exact hm⟩
  intro n
  by_cases hn : n = 0
  · rw [num_false (by simp [badPlane,hn]),mul_zero]; exact Nat.zero_le _
  let S := plane n hn
  have he := uniform (restriction (r := r) S) (plane_surj S) missed
  rw [show badPlane n (r := r) = (fun b => missed (restriction S b)) by
    funext b; simp [badPlane,hn,S]]
  rw [card_space K (Normal K),show finrank K (Normal K) = 3 by simp [Normal,Three]]
  apply (Nat.mul_le_mul_left_iff (Nat.card_pos (α := Pair K r))).mp
  rw [mul_left_comm _ (Nat.card K^3),he,Nat.card_prod]
  convert Nat.mul_le_mul_left (Nat.card (Family K r)) (losses hr hq).2 using 1 <;> ring

end WordTests.Pencil
