module

public import Proofs.Parity

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f g : Perm V → ℝ} {r : V}

/-- Incorporating the sign makes the second cochain symmetric in the right block. -/
def twist (g : Perm V → ℝ) (σ : Perm V) := (Perm.sign σ : ℤ) * g σ

theorem twist_abs (σ : Perm V) : |twist g σ| = |g σ| := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [twist, h]

theorem Face.twist_swap (hg : Face S g) (i j : V) (hi : i ∈ S) (hj : j ∈ S) :
    shift i j (twist g) = twist g := by
  funext σ
  unfold shift twist
  by_cases h : i = j
  · rw [h, show swap j j = (1 : Perm V) by simp; rfl, mul_one]
  rw [map_mul, Perm.sign_swap h, hg.alt σ i j hi hj h]
  simp

theorem pair_CS (f g : Perm V → ℝ) : pair f (twist g) ^ 2 ≤ pair f f * pair g g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ f (twist g)
  have he (σ) : (twist g σ) ^ 2 = g σ * g σ := by
    rw [← sq_abs, twist_abs, sq_abs, sq]
  simpa only [pair, he, sq] using h

theorem cup_comm (f g : Perm V → ℝ) : cup f g = cup g f := by
  unfold cup
  congr 1
  exact sum_congr rfl fun σ _ => by ring

theorem pivot_cup (_hr : r ∈ S) (hg : Face (insert r Sᶜ) g) :
    pair (pivot (insert r Sᶜ) r f) (twist g) =
      (insert r Sᶜ).card * (Fintype.card (Perm V) : ℝ) * cup f g := by
  rw [pivot_pair (fun i hi => hg.twist_swap r i (mem_insert_self _ _) hi)]
  change _ = _ * (pair f (twist g) / _)
  have h : (0 : ℝ) < Fintype.card (Perm V) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem right_card (hr : r ∈ S) : (insert r Sᶜ).card = Sᶜ.card + 1 := by
  rw [card_insert_of_notMem (by simpa using hr)]

theorem swap_slots (hr : r ∈ S) : insert r (insert r Sᶜ)ᶜ = S := by
  ext i
  simp
  grind

/-- Euclidean bound derived by a single pivot average. -/
theorem euclidean (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    (weight p : ℝ) * weight q * cup f g ^ 2 ≤ Fintype.card V := by
  let T := insert r Sᶜ
  have t : T.card = q + 1 := by rw [← ht]; exact right_card hr
  have nt : Tᶜ.card = p := by
    have := card_add_card_compl S
    have := card_add_card_compl T
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Tᶜ.card by omega)
  have hf' := hf.energy_bound i (mem_compl.mp hi) p hs
  have hg' := hg.energy_bound j (mem_compl.mp hj) q t
  have hfg := mul_le_mul hf' hg' (mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => mul_self_nonneg _)) (by positivity)
  have tpos : (0 : ℝ) < T.card := by exact_mod_cast (show 0 < T.card by omega)
  have spos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  let m : ℝ := Fintype.card (Perm V)
  have mpos : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let F := pivot T r f
  have cs : ((T.card : ℝ) * m * cup f g) ^ 2 ≤ pair F F * pair g g := by
    have h := pair_CS F g
    rw [show pair F (twist g) = _ from pivot_cup hr hg (f := f)] at h
    exact h
  have e : (S.card : ℝ) * pair F F = T.card * (Fintype.card V : ℝ) * pair f f :=
    hf.energy hr
  refine le_of_mul_le_mul_left ?_ (show 0 < (S.card : ℝ) * T.card ^ 2 * m ^ 2 by positivity)
  calc
    _ = S.card * ((weight p : ℝ) * weight q) * ((T.card : ℝ) * m * cup f g) ^ 2 := by ring
    _ ≤ S.card * ((weight p : ℝ) * weight q) * (pair F F * pair g g) :=
      mul_le_mul_of_nonneg_left cs (by positivity)
    _ = (S.card * pair F F) * weight p * (weight q * pair g g) := by ring
    _ = T.card * (Fintype.card V : ℝ) * ((weight p * pair f f) * (weight q * pair g g)) :=
      by rw [e]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfg
      (show 0 ≤ T.card * (Fintype.card V : ℝ) by positivity)).trans_eq (by unfold m; ring)

end
end ProductVolume
