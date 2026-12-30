module

public import Proofs.ConvexLawRigidity
public import Proofs.ConvexLawLinearLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]
variable {r s : ℕ → ℝ} {mode : ℕ → Option ℕ}
  {F V : ∀ n, Matrix (J n) (I n) ℂ} {d : ∀ n, J n → ℝ}
  (S : Setup I J r s mode γ p)
include S


theorem Setup.gap_iff (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (error : Bool) (ρ : ℝ) (hr : 0 < ρ) (e : ℕ → ℝ)
    (hb : ∀ n, Benchmark (r n) (s n) ρ (e n)) :
    Tendsto (fun n => gapTerm error (mode n) (r n) (s n) ρ (e n) (F n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0) := by
  let δ := min ρ (min (min γ p) (min (1-γ) (1-p)))/2
  have ha := S.limit.hg
  have ha' := sub_pos.mpr S.limit.hr
  have hd := S.limit.hp
  have hd' := sub_pos.mpr S.limit.hq
  have hδ : 0 < δ := by unfold δ;positivity
  have ht : δ < min ρ (min (min γ p) (min (1-γ) (1-p))) := half_lt_self (by positivity)
  simp only [lt_min_iff] at ht
  have hg := S.aspect.eventually (Icc_mem_nhds ht.2.1.1 (show γ < 1-δ by linarith [ht.2.2.1]))
  have hp := S.density.eventually (Icc_mem_nhds ht.2.1.2 (show p < 1-δ by linarith [ht.2.2.2]))
  obtain ⟨C,K,hc,hk,hu,hl⟩ := controls hδ ρ
  have hh := (hg.and hp).mono (fun n hn => (S.plan n).rigid (F n) hδ hn.1 hn.2
    ⟨ht.1.le,le_rfl⟩ hc hk hl hu (S.dim n) (he n) (hF n) (hb n) error)
  have hoff : Tendsto (fun n => offset ρ (Fintype.card (I n))/δ) atTop (𝓝 0) := by
    simpa using (S.offset_zero ρ).div_const δ
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (h.add hoff).const_mul (2*K)) (hh.mono fun _ h => h.1)
      (hh.mono fun _ h => h.2.1)
  intro h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hoff.neg)
    (by simpa using (h.const_mul (ρ*C)).add hoff) (hh.mono fun _ h => h.2.2.1)
    (hh.mono fun _ h => h.2.2.2)

theorem Setup.kernel_reverse (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n))
    (hh : Tendsto (fun n => active (s n) (mode n) (F n) (kernel 1)) atTop
      (𝓝 (sigmaLaw γ p (fun x => kernel 1 (x/γ))))) :
    Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0) := by
  obtain ⟨e,y,hy,hb,ht⟩ := S.benchmark_limit zero_lt_one
  have hr : sigmaLaw γ p (fun x => kernel 1 (x/γ)) = 1-y := S.limit.sigma_error zero_lt_one hy
  rw [hr] at hh
  apply (S.gap_iff hF he true 1 zero_lt_one e hb).mp
  have hz := hh.sub ((tendsto_const_nhds (x:=(1:ℝ))).sub ht)
  rw [sub_self] at hz
  apply hz.congr'
  refine Eventually.of_forall fun n => ?_
  change active (s n) (mode n) (F n) (kernel 1) - (1-e n) = gapTerm _ _ _ _ _ _ _
  have hp := (S.plan n).hp
  cases hm : mode n with
  | none =>
    rw [active,independent _ hp zero_le_one]
    simp [kernel,gapTerm,mmseGap,mul_div_cancel_left₀ _ hp.ne']
  | some k =>
    rw [active,fixed _ hp (S.plan n).hq ((S.plan n).count k hm) zero_le_one]
    simp [kernel,gapTerm,mul_div_cancel_left₀ _ hp.ne']

theorem Setup.active_iff (hF : ∀ n, PosDef (F n*(F n)ᴴ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n)) :
    Tendsto (fun n => subframeLoss (r n) (F n)/Fintype.card (I n)) atTop (𝓝 0) ↔
    ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) →
      Tendsto (fun n => active (s n) (mode n) (F n) f) atTop
        (𝓝 (sigmaLaw γ p (fun x => f (x/γ)))) := by
  constructor
  · rintro h f hf ⟨K,hk,hb⟩
    have hh := S.linear hF he h hf hk hb
    have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub S.density).mul_const (f 0)
    have hu := (hh.sub ht).div S.density S.limit.hp.ne'
    simpa only [reference,add_sub_cancel_left,mul_div_cancel_left₀ _ S.limit.hp.ne',active] using! hu
  intro h
  have hc : ContinuousOn (kernel 1) (Set.Ici 0) := by
    unfold kernel
    fun_prop (disch := intro x hx; have hx' : 0 ≤ x := hx; positivity)
  have hh := h _ hc ⟨1,zero_le_one,fun x hx => by
    rw [kernel,one_mul,one_mul,abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)⟩
  exact S.kernel_reverse hF he hh

end ConvexLaw

end ManovaMoments
