module

public import Proofs.Degree
public import Proofs.Simultaneous

@[expose] public section

namespace JSJLocal

open Filter Topology
open scoped Simplicial

variable {A : Type} [Group A] {k p r : ℕ} [Fact p.Prime]

/-- Input on a cover with r fixed sheets. A minimizing cycle may be used. -/
def PairData (p k r : ℕ) (W : ℝ) : Prop :=
  ∃ (X : SSet.{0}) (n : ℕ) (x : Fin n → X _⦋width k+1⦌) (c : Fin n → ZMod p)
    (Y : Fin r → X _⦋2⦌ → ℤ) (z : Fin r → X _⦋1⦌ → ZMod p) (a : X _⦋2⦌ → ℤ),
    (n : ℝ) ≤ W ∧ Cycle Finset.univ c x ∧
    (∀ i, ∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * Y i b) ∧
    (∀ j, Closed (ZMod p) (z j)) ∧ (∃ t : X _⦋1⦌ → ℤ, ∀ b, δ ℤ t b = p * a b) ∧
    (∀ i j, i ≠ j → ∑ u, c u * form (red p a) (red p (Y i)) (z j) k (x u) = 0) ∧
    ∀ i, ∑ u, c u * form (red p a) (red p (Y i)) (z i) k (x u) ≠ 0

noncomputable def factor (p k : ℕ) : ℝ := 2^k * Real.log p / Real.log 2

theorem lower_cost {W : ℝ} (h : PairData p k r W) (hr : 0 < r) : r * factor p k < W := by
  obtain ⟨X,n,x,c,Y,z,a,hn,hc,hy,hz,ha,hoff,hon⟩ := h
  have H := simultaneous hc Y z hy hz hr a ha hoff hon
  rw [Finset.card_univ, Fintype.card_fin] at H
  have hh : (p : ℝ)^(r * 2^k) < 2 ^ n := by exact_mod_cast H
  have hh' := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _) hh
  rw [Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh'
  unfold factor
  rw [← mul_div_assoc, ← mul_assoc]
  exact ((div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hh').trans_le hn

noncomputable def cost (W : Subgroup (Free A) → ℝ) (H : Subgroup (Free A)) := W H / H.index

structure CoverCosts (p k : ℕ) (W : Subgroup (Free A) → ℝ) : Prop where
  nonneg : ∀ H, H.FiniteIndex → 0 ≤ W H
  transfer : ∀ H K, H.FiniteIndex → K.FiniteIndex → K ≤ H → cost W K ≤ cost W H
  handles : ∀ H, H.FiniteIndex → fixedCosets H = ∅ →
    1 + (1 - 1/(p:ℝ))*H.index ≤ W H ∧
    W H ≤ 3 * (2*(k:ℝ)+3) * (2*k+4) * (1 + (1 - 1/(p:ℝ))*H.index)
  lens : ∀ H, H.FiniteIndex → 0 < (fixedCosets H).ncard →
    PairData p k (fixedCosets H).ncard (W H)

variable {W : Subgroup (Free A) → ℝ} {H : ℕ → Subgroup (Free A)}

omit [Fact p.Prime] in
theorem converges (h : CoverCosts p k W) (hm : Antitone H) (hf : ∀ i, (H i).FiniteIndex) :
    Tendsto (cost W ∘ H) atTop (𝓝 (⨅ i, cost W (H i))) := by
  apply tendsto_atTop_ciInf (f := cost W ∘ H)
  · exact fun i j hij => h.transfer _ _ (hf i) (hf j) (hm hij)
  · refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_nonneg (h.nonneg _ (hf i)) (Nat.cast_nonneg _)

omit [Fact p.Prime] in
theorem normal_estimate [Nontrivial A] (h : CoverCosts p k W) (hm : Antitone H)
    (hi : (⨅ i, H i) = ⊥) (hf : ∀ i, (H i).FiniteIndex) (hn : ∀ i, (H i).Normal) :
    1 - 1/(p:ℝ) ≤ ⨅ i, cost W (H i) ∧
    (⨅ i, cost W (H i)) ≤ 3 * (2*(k:ℝ)+3) * (2*k+4) * (1 - 1/(p:ℝ)) := by
  let L : ℝ := 1 - 1/(p:ℝ)
  let C : ℝ := 3 * (2*(k:ℝ)+3) * (2*k+4)
  have he : Tendsto (fun i => (1 + L * (H i).index) / (H i).index) atTop (𝓝 L) := by
    have hg := degree_growth hm hi hf
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hg)
    have hc : Tendsto (fun i => ((H i).index : ℝ)⁻¹ + L) atTop (𝓝 L) := by
      simpa using ht.add_const L
    refine hc.congr' (Eventually.of_forall fun i => ?_)
    have hd : ((H i).index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.finiteIndex_iff.mp (hf i))
    dsimp
    rw [add_div,one_div,mul_div_cancel_right₀ _ hd]
  have hc := converges h hm hf
  constructor
  · apply le_of_tendsto_of_tendsto he hc
    filter_upwards [eventually_free hm hi hn] with i hi'
    exact div_le_div_of_nonneg_right (h.handles _ (hf i) hi').1 (Nat.cast_nonneg _)
  · apply le_of_tendsto_of_tendsto hc (he.const_mul C)
    filter_upwards [eventually_free hm hi hn] with i hi'
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.handles _ (hf i) hi').2 (Nat.cast_nonneg _)

theorem nonnormal_estimate {θ : ℝ} (hθ : 0 ≤ θ)
    (h : CoverCosts p k W) (hm : Antitone H) (hf : ∀ i, (H i).FiniteIndex)
    (hx : ∀ i, θ * (H i).index < (fixedCosets (H i)).ncard) :
    θ * factor p k ≤ ⨅ i, cost W (H i) := by
  have hp := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have he : 0 ≤ factor p k := by unfold factor; positivity
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (converges h hm hf)
  intro i
  have hi : 0 < (fixedCosets (H i)).ncard := Nat.cast_pos (α := ℝ) |>.mp
    ((mul_nonneg hθ (Nat.cast_nonneg _)).trans_lt (hx i))
  have hd : 0 < ((H i).index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp (hf i)))
  refine (le_div_iff₀ hd).mpr ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (hx i).le he).trans (lower_cost (h.lens _ (hf i) hi) hi).le

theorem gap_towers (A : Type) [Group A] [Finite A] [Nontrivial A]
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ N H : ℕ → Subgroup (Free A), Antitone N ∧ (⨅ i, N i) = ⊥ ∧
      (∀ i, (N i).FiniteIndex ∧ (N i).Normal) ∧
      (∀ K : Subgroup (Free A), K.FiniteIndex → ∃ i, N i ≤ K) ∧
      Antitone H ∧ (⨅ i, H i) = ⊥ ∧ (∀ i, (H i).FiniteIndex) ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, ∀ W : Subgroup (Free A) → ℝ, CoverCosts p k W →
      ∃ L B : ℝ, Tendsto (cost W ∘ N) atTop (𝓝 L) ∧ Tendsto (cost W ∘ H) atTop (𝓝 B) ∧
        1 - 1/(p:ℝ) ≤ L ∧ L ≤ 3 * (2*(k:ℝ)+3) * (2*k+4) * (1 - 1/(p:ℝ)) ∧
        θ * factor p k ≤ B := by
  obtain ⟨N,hn,hi,hf,hc⟩ := normal_tower A
  obtain ⟨H,hm,hj,hg⟩ := fixed_point_tower (A := A) ht
  refine ⟨N,H,hn,hi,hf,hc,hm,hj,fun i => (hg i).1,?_⟩
  intro p hp k W hW
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂⟩ := normal_estimate hW hn hi (fun i => (hf i).1) (fun i => (hf i).2)
  exact ⟨_,_,converges hW hn (fun i => (hf i).1),converges hW hm (fun i => (hg i).1),
    h₁,h₂,nonnormal_estimate hθ hW hm (fun i => (hg i).1) (fun i => (hg i).2.2)⟩

end JSJLocal
