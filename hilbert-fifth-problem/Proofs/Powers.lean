module
public import Proofs.Probe
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Probe
variable (d : Probe G E)

omit [IsTopologicalGroup G] in
theorem linearPow {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (n : ℕ), n*‖d.p g‖ < c →
      ‖d.p (g^n) - (n:ℝ) • d.p g‖ ≤ ε*(n*‖d.p g‖) := by
  obtain ⟨c,hc,e⟩ := d.small _ (d.flat ε p)
  refine ⟨c,hc,fun g n h => ?_⟩
  induction n with
  | zero => simp [d.one]
  | succ n ih =>
    have k : (n:ℝ)*‖d.p g‖ < c :=
      lt_of_le_of_lt (by gcongr;omega) h
    have v := e g n k g
    rw [pow_succ',Nat.cast_succ,add_smul,one_smul,
      show d.p (g*g^n) - ((n:ℝ) • d.p g + d.p g) =
        d.p (g*g^n)-d.p (g^n)-d.p g + (d.p (g^n)-(n:ℝ) • d.p g) by abel]
    exact (norm_add_le _ _).trans ((add_le_add v (ih k)).trans_eq (by ring))

theorem inverse {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ g in 𝓝 (1:G), ‖d.p g⁻¹ + d.p g‖ ≤ ε*‖d.p g‖ := by
  filter_upwards [((continuousAt_inv (x:=(1:G))).tendsto.eventually
    (show ∀ᶠ h in 𝓝 (1:G)⁻¹, ∀ q, ‖d.p (q*h)-d.p h-d.p q‖ ≤ ε*‖d.p q‖ from by
      rw [inv_one]; exact d.flat _ p))] with g e
  have r := e g
  rw [mul_inv_cancel,d.one,zero_sub,← neg_add',norm_neg] at r
  exact r

theorem linearZpow {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : G) (n : ℤ), |(n:ℝ)| *‖d.p g‖ < c →
      ‖d.p (g^n) - (n:ℝ) • d.p g‖ ≤ ε*(|(n:ℝ)| *‖d.p g‖) := by
  let δ := min (ε/3) 1
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,e⟩ := d.linearPow hp
  obtain ⟨a,ha,f⟩ := d.small _ (d.inverse hp)
  refine ⟨min c a,lt_min hc ha, fun g n => ?_⟩
  induction n using Int.negInduction with
  | nat n =>
    simp only [Int.cast_natCast,Nat.abs_cast,zpow_natCast,lt_min_iff]
    intro h; exact (e _ _ h.1).trans (by gcongr; exact (min_le_left _ _).trans (by linarith))
  | neg _ n =>
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,zpow_neg,zpow_natCast,lt_min_iff]
    intro h
    have t := e g n h.1
    have m := f g n h.2
    change ‖d.p (g^n)⁻¹ + d.p (g^n)‖ ≤ δ*‖d.p (g^n)‖ at m
    have l := norm_le_norm_sub_add (d.p (g^n)) ((n:ℝ) • d.p g)
    rw [norm_smul,Real.norm_eq_abs,Nat.abs_cast] at l
    rw [neg_smul,sub_neg_eq_add,show d.p (g^n)⁻¹ + (n:ℝ) • d.p g =
      (d.p (g^n)⁻¹ + d.p (g^n)) - (d.p (g^n)-(n:ℝ) • d.p g) by abel]
    have r : ‖d.p (g^n)‖ ≤ 2*((n:ℝ)*‖d.p g‖) := by
      nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ 1 from min_le_right _ _)
        (show 0 ≤ (n:ℝ)*‖d.p g‖ by positivity)]
    apply (norm_sub_le _ _).trans
    have k : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_left _ _]
    nlinarith [mul_le_mul_of_nonneg_left r hp.le,
      mul_le_mul_of_nonneg_right k (show 0 ≤ (n:ℝ)*‖d.p g‖ by positivity)]

end Probe
end Gleason
