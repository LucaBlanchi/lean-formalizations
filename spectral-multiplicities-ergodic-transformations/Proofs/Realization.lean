module

public import Proofs.Rank

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module Finset

/-- A finite-dimensional model of the algebraic fibre conditions. -/
def model (m r : ℕ) [NeZero m] [NeZero r] :
    Fibre m r (ZMod (m.lcm r) → ℂ) := by
  let d := m.lcm r
  let A := ZMod.castHom (Nat.dvd_lcm_left m r) (ZMod m)
  let C := ZMod.castHom (Nat.dvd_lcm_right m r) (ZMod r)
  let f (z : ZMod m) := (z.val : ℂ) + 1
  let L (i : ZMod m) (k : ZMod d) := f (i - A k)
  let P (j : ZMod r) (k : ZMod d) : ℂ := if j = C k then 1 else 0
  refine {
    T := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.subRight 1)
    L := fun i => LinearMap.mulLeft ℂ (L i)
    P := fun j => LinearMap.mulLeft ℂ (P j)
    commute := fun i j x => mul_left_comm _ _ _
    preserves := fun i j x => mul_left_comm _ _ _
    shiftL := ?_
    shiftP := ?_
    free := ?_
    complete := ?_
    project := ?_
  }
  · intro i x
    funext k
    change f (i - A k) * x (k-1) = f (i - 1 - A (k-1)) * x (k-1)
    rw [map_sub, map_one, sub_sub_sub_cancel_right]
  · intro j x
    funext k
    change P j k * x (k-1) = P (j-1) (k-1) * x (k-1)
    simp only [P, map_sub, map_one, sub_left_inj]
  · intro i hi x hx he
    apply hx
    funext k
    have hk : f (0 - A k) * x k = f (i - A k) * x k := congrFun he k
    by_contra hn
    have hf : (↑(0 - A k).val : ℂ) = ↑(i - A k).val :=
      add_right_cancel (mul_right_cancel₀ hn hk)
    have ht : (0 - A k).val = (i - A k).val := by exact_mod_cast hf
    exact hi (sub_left_inj.mp (ZMod.val_injective m ht)).symm
  · ext x k
    rw [LinearMap.sum_apply, Finset.sum_apply]
    change ∑ j : ZMod r, P j k * x k = x k
    rw [← sum_mul]
    simp [P]
  · intro i j x
    funext k
    change P i k * (P j k * x k) = (if i = j then P j * x else 0) k
    by_cases hj : j = C k
    · subst j
      split <;> simp_all only [P, ite_true, ite_false, one_mul, zero_mul,
        Pi.mul_apply, Pi.zero_apply]
    · split <;> simp [P, hj]

variable {m r : ℕ} [NeZero m] [NeZero r]

/-- Every realization attains the same retained dimensions, independently of
the choice of model for each orbit. -/
def occurs {B : Type} [AddCommGroup B] (m : ℕ) [NeZero m]
    (v : B ≃+ B) (D : AddSubgroup B) (k : ℕ) : Prop :=
  ∃ (b : B) (r : ℕ) (_ : NeZero r), b ∈ D ∧ r = Function.minimalPeriod v b ∧
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H) (_ : FiniteDimensional ℂ H)
      (_ : Nontrivial H) (F : Fibre m r H), finrank ℂ H ≤ m.lcm r ∧
      finrank ℂ (LinearMap.range (F.projection (labels v D b r))) = k

lemma occurs_iff {B : Type} [AddCommGroup B] (v : B ≃+ B) (D : AddSubgroup B)
    (hp : ∀ b, 0 < Function.minimalPeriod v b) (k : ℕ) :
    occurs m v D k ↔ k ∈ retained m v D '' (D : Set B) := by
  constructor
  · rintro ⟨b, r, hr, hb, he, H, iH, iM, iF, iN, F, hu, rfl⟩
    refine ⟨b, hb, ?_⟩
    rw [(F.rank_formula hu).2, labels_card, retained, ← he]
  · rintro ⟨b, hb, rfl⟩
    let r := Function.minimalPeriod v b
    let _ : NeZero r := ⟨(hp b).ne'⟩
    let _ : NeZero (m.lcm r) := ⟨(Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)).ne'⟩
    let F := model m r
    have hdim : finrank ℂ (ZMod (m.lcm r) → ℂ) = m.lcm r := by rw [finrank_pi, ZMod.card]
    refine ⟨b, r, inferInstance, hb, rfl, _, _, _, inferInstance, inferInstance, F, hdim.le, ?_⟩
    rw [(F.rank_formula hdim.le).2, labels_card]
    rfl

theorem realization_proof (m : ℕ) [NeZero m] :
    ∃ (B : Type) (_ : AddCommGroup B) (v : B ≃+ B) (D : Set ℕ → AddSubgroup B),
      Countable B ∧ (∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b = 0) ∧
      (∀ b, 0 < Function.minimalPeriod v b) ∧ Monotone D ∧
      ∀ E : Set ℕ, m ∈ E → 0 ∉ E → E = {k | occurs m v (D E) k} := by
  obtain ⟨B, inst, v, D, hc, ht, hp, hd, he⟩ := orbit_proof m (NeZero.pos _)
  refine ⟨B, inst, v, D, hc, ht, hp, hd, ?_⟩
  intro E hm h0
  ext k
  rw [Set.mem_ofPred, occurs_iff v (D E) hp, ← (he E hm h0).2]

end SpectralMultiplicity
