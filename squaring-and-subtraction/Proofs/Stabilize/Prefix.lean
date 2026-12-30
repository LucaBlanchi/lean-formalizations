module

public import Proofs.Stabilize.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A short prefix in a narrow strip at a tower admits a polynomial
description on a uniformly bounded refinement of the tower variable.
The quiet interval is selected within a fixed distance of the output. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Set Topology Polynomial

variable {D C : ℕ}

def Grid (t y j : ℕ) : Prop :=
  j+1 ≤ t ∧ ∃ q : ℤ[X], PositiveCoeffs q ∧ q.eval 1 ≤ tower (t-j-1) ∧
    q.eval (tower (t-j) : ℤ) = y

lemma grid_bound (hD : 0 < D) (C : ℕ) :
    ∃ J : ℕ, ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, length y ≤ t+C → tower t^D ≤ 2*y →
      y ≤ 2*tower t^D → y * tower (t-2) < tower t^D*(tower (t-2)+1) →
      ∃ j ≤ J, Grid t y j := by
  by_contra! h
  have pick (i : ℕ) : ∃ t ≥ i, ∃ y : ℕ, length y ≤ t+C ∧ tower t^D ≤ 2*y ∧
      y ≤ 2*tower t^D ∧ y * tower (t-2) < tower t^D*(tower (t-2)+1) ∧
      ∀ j ≤ i, ¬ Grid t y j := by
    obtain ⟨t,ht,ht'⟩ := frequently_atTop.mp (h i) i
    exact ⟨t,ht,ht'⟩
  choose t hge y hle hlo hhi hclose bad using pick
  have ex (i : ℕ) : ∃ a : ℕ → ℕ, Chain a (t i+C) ∧ a (t i+C) = y i := by
    have := (tower_big _).trans ((Nat.le_self_pow hD.ne' _).trans (hlo i))
    exact longer (by omega) (hle i)
  choose A hc ha using ex
  let δ : ℝ := D/2^C
  have hd : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun i => scale (A i) (t i+C)) atTop (𝓝 δ) := by
    have up : Tendsto (fun i => t i+C) atTop atTop :=
      tendsto_atTop_mono (fun i => by change i ≤ t i+C; have := hge i; omega) tendsto_id
    have hv := vanishing (tendsto_const_nhds (x:=(1:ℝ))) up
    have hu : Tendsto (fun i => δ + 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x:=δ) |>.add hv)
    have hl : Tendsto (fun i => δ - 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x:=δ) |>.sub hv)
    refine hl.squeeze hu (fun i => ?_) (fun i => ?_)
    · change δ - 1/(2:ℝ)^(t i+C) ≤ scale (A i) (t i+C)
      rw [scale,ha]
      exact (coarse_scale (C:=C) hD (hlo i) (hhi i)).1
    change scale (A i) (t i+C) ≤ δ + 1/(2:ℝ)^(t i+C)
    rw [scale,ha]
    exact (coarse_scale (C:=C) hD (hlo i) (hhi i)).2
  obtain ⟨B,hB⟩ := exists_nat_gt (8 / (δ/2))
  have hd' : 0 < δ/2 := by positivity
  have ub := (div_lt_iff₀ hd').mp hB
  obtain ⟨K,J,hK⟩ := limit_shadow hd hc ht
  have hev := ht.eventually (le_mem_nhds (show δ/2 < δ by linarith))
  obtain ⟨i,hi,⟨b,hb,he,al⟩,hl⟩ := frequently_atTop.mp (hK.and_eventually hev)
    (required (C+J) (3*B) (C+2)+K+2*J+1)
  have eq : b (t i+C) = tower (t i) ^ D := by
    apply lg_inj (hb.1 _ le_rfl).1 (by have := tower_big (t i); positivity)
    rw [he,lg_pow,tower_lg,pow_add]
    unfold δ
    field_simp
  have := hge i
  obtain ⟨S,hS,hq⟩ := (hc i).marked
  have hfew := (hc i).few hd' hl ub
  let w := required (C+J) (3*B) (C+2)
  have size : w+K+2*J+1 ≤ i := hi
  obtain ⟨d,c,hk,hl,len,hgap⟩ := quiet_gap
    (show required (C+J) (3*B) (C+2) + (t i-w) ≤ t i+C by change w+_ ≤ _;omega) S (by omega)
  have qr := hq d c (by omega) hgap
  obtain ⟨m,hm⟩ := aligned_cut (hc i) hb al eq hD
    (by rw [ha,eq]; exact hclose i) qr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let j := t i - (c-J)
  have hj : t i-j = c-J := by unfold j;omega
  obtain ⟨q,hq₁,_⟩ := qr.replay (hc i) (by omega) (by omega) hm
  obtain ⟨pos,low,ev⟩ := hq₁ _ le_rfl (.inr (by omega))
  refine bad i j (by unfold j;omega) (And.intro (by unfold j;omega)
    ⟨q (t i+C),pos,?_,?_⟩)
  · rw [hj]
    refine low.trans ?_
    norm_cast
    refine le_trans ?_ (tower_mono (show d+(t i+C-c) ≤ c-J-1 by omega))
    rw [tower_add]
    exact Nat.pow_le_pow_left ((hc i).size (by omega)) _
  rw [hj,ev,ha]

end AMC.Stabilize
