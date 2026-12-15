module

public import Matrices.BinaryMultiplicity
public import Matrices.BinaryPrimitiveLimit
public import Matrices.BinaryRegular
public import Matrices.BinaryScale

@[expose] public section

namespace Matrices
open MeasureTheory Submodule Filter Module Real
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}

abbrev PlaneWeight (n : ℕ) := Submodule ℝ (EuclideanSpace ℝ (Fin n)) → ℝ

def pairWeight (w : PlaneWeight n) (p : PlanePair n) : ℝ :=
  w (span ℝ {p.1,p.2})

theorem binaryDomain_bound {Y : ℝ} (hy : 0 < Y) {p : PlanePair n} (hp : binaryDomain Y p) :
    ‖p‖ ≤ 2 + 4*Y := by
  obtain ⟨hr,ha,hb⟩ := hp
  have hn := norm_pos_iff.mpr hr.nz
  have hu : ‖p.1‖ ≤ 2 := by
    nlinarith [hr.prod_le,mul_le_mul_of_nonneg_left hr.length hn.le]
  have hv : ‖p.2‖ ≤ 2 * Y * ‖p.1‖ := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [hr.prod_le]
  rw [Prod.norm_def]
  exact max_le (by linarith) (by nlinarith)

theorem binaryDomain_sqrt {X Y : ℝ} (hx : 0 < X) (p : PlanePair n) :
    binaryDomain Y ((√X)⁻¹ • p) ↔ BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ X ∧
      binaryArea p.1 p.2 < Y * ‖p.1‖^2 := by
  have hr : 0 < (√X)⁻¹ := by positivity
  simp only [binaryDomain,Prod.smul_fst,Prod.smul_snd,binaryReduced_smul_iff hr,
    binaryArea_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,inv_pow,sq_sqrt hx.le,
    inv_mul_le_iff₀ hx,mul_one,mul_left_comm Y X⁻¹,mul_lt_mul_iff_right₀ (inv_pos.mpr hx)]

open scoped Classical in
def pairTerm (Y : ℝ) (s : Bool) (w : PlaneWeight n) (p : PlanePair n) :=
  if binaryArea p.1 p.2 < Y * ‖p.1‖^2 ∧ (s = true → BinaryStrict p.1 p.2) then pairWeight w p else 0

def pairIntegral (Y : ℝ) (w : PlaneWeight n) := ∫ p, binaryCut Y false (pairWeight w) p

theorem pairTerm_limit (hn : 2 ≤ n) {Y M : ℝ} (hy : 0 < Y) (s : Bool)
    (w : PlaneWeight n) (hm : 0 ≤ M) (hb : ∀ W, |w W| ≤ M)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p) :
    Tendsto (fun X => (∑ p ∈ binaryPairs n X, pairTerm Y s w p) / X^n)
      atTop (𝓝 (pairIntegral Y w)) := by
  classical
  have ha : (∫ p, binaryCut Y s (pairWeight w) p) = pairIntegral Y w := by
    apply integral_congr_ae
    filter_upwards [binaryRegular_ae hn Y] with p hp
    simp only [binaryCut,(hp.membership s).self_of_nhds,(hp.membership false).self_of_nhds]
  rw [← ha]
  refine (pair_riemann_sum _ (binaryCut_ae_continuous hn Y s _ hc) hm ?_
    (M := 2+4*Y) ?_ (binaryPairs n) ?_ ?_).congr' ?_
  · intro p
    unfold binaryCut
    split
    · exact hb _
    · rwa [abs_zero]
  · intro p h
    apply binaryDomain_bound hy
    by_contra ht
    simp [binaryCut,ht] at h
  · intro X _ p hp
    exact ⟨(mem_binaryPairs.mp hp).1,(mem_binaryPairs.mp hp).2.1⟩
  · intro X hx p h₁ h₂ hne
    have h : binaryDomain Y ((√X)⁻¹ • p) := by
      by_contra ht
      simp [binaryCut,ht] at hne
    obtain ⟨hr,ha,_⟩ := (binaryDomain_sqrt (zero_lt_one.trans_le hx) p).mp h
    exact mem_binaryPairs.mpr ⟨h₁,h₂,hr,ha⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    apply congrArg (fun a : ℝ => a / X^n)
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_,_,hr,ha⟩ := mem_binaryPairs.mp hp
    have ht : 0 < (√X)⁻¹ := by positivity
    simp only [binaryCut,binaryDomain_sqrt hx,hr,ha,true_and,Prod.smul_fst,Prod.smul_snd,
      binaryStrict_smul_iff ht,pairTerm,pairWeight,binary_span_smul ht]

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Finset
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}

def ratWeight (w : PlaneWeight n) (W : Submodule ℚ (Fin n → ℚ)) : ℝ := w (euclideanSpan W)

def normalizedPair (Y : ℝ) (s : Bool) (w : PlaneWeight n) (X : ℝ) :=
  (∑ p ∈ binaryPairs n X, pairTerm Y s w p) / X^n

theorem normalized_comparison [NeZero n] {X Y M : ℝ} (hx : 0 < X) (hy : 0 < Y) (hm : 0 ≤ M)
    (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W) (hb : ∀ W, |w W| ≤ M) :
    normalizedPair Y true w X ≤ 4 * normalizedSum n (latticeWeight (ratWeight w)) X ∧
    4 * normalizedSum n (latticeWeight (ratWeight w)) X ≤
      4 * normalizedPair Y false w X - 3 * normalizedPair Y true w X + 4*binaryCost n*M / Y := by
  classical
  have hh := binary_pair_sandwich X (ratWeight w) (fun _ => hw _) (pairWeight w) (pairTerm Y true w)
    (by
      intro p hp
      obtain ⟨hu,hv,_⟩ := mem_binaryPairs.mp hp
      rw [ratWeight,binaryPlane_span hu hv]; rfl)
    (by
      intro p _
      unfold pairTerm
      split
      · rename_i h
        exact ⟨hw _,le_rfl,fun _ => h.2 rfl⟩
      · exact ⟨le_rfl,hw _,fun h => False.elim (h rfl)⟩)
  have he : (∑ p ∈ binaryPairs n X, pairWeight w p) =
      (∑ p ∈ binaryPairs n X, pairTerm Y false w p) + ∑ p ∈ cuspPairs n X Y, pairWeight w p := by
    rw [cuspPairs,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases lt_or_ge (binaryArea p.1 p.2) (Y * ‖p.1‖^2) with h|h
    · simp [pairTerm,h,h.not_ge]
    · simp [pairTerm,h,h.not_gt]
  have hc := (le_abs_self _).trans (binary_cusp_weight hx.le hy hm (pairWeight w) (fun p _ => hb _))
  rw [he] at hh
  unfold normalizedPair normalizedSum
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← sub_div]
  refine ⟨div_le_div_of_nonneg_right hh.1 (by positivity),?_⟩
  rw [div_le_iff₀ (pow_pos hx n), add_mul,div_mul_cancel₀ _ (pow_pos hx n).ne']
  rw [show 4*binaryCost n*M / Y * X^n = 4*(binaryCost n*X^n / Y*M) by ring]
  linarith [hh.2]

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Finset
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}

theorem lattice_of_cut_integral (hn : 2 ≤ n) {M L : ℝ} (hm : 0 ≤ M)
    (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W) (hb : ∀ W, |w W| ≤ M)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p)
    (ht : Tendsto (fun Y => pairIntegral Y w) atTop (𝓝 L)) :
    Tendsto (normalizedSum n (latticeWeight (ratWeight w))) atTop (𝓝 (L/4)) := by
  have : NeZero n := ⟨by omega⟩
  have hh {Y : ℝ} (hy : 0 < Y) (s : Bool) :
      Tendsto (normalizedPair Y s w) atTop (𝓝 (pairIntegral Y w)) :=
    pairTerm_limit hn hy s w hm hb hc
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨Y,hy,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (ht.eventually (lt_mem_nhds (show 4*a < L by linarith)))).exists
    filter_upwards [eventually_gt_atTop 0,(hh hy true).eventually (lt_mem_nhds he)] with X hx h
    linarith [(normalized_comparison hx hy hm w hw hb).1]
  · intro b hb'
    have h' : Tendsto (fun Y => pairIntegral Y w + 4*binaryCost n*M / Y) atTop (𝓝 L) := by
      simpa using ht.add (tendsto_const_nhds.div_atTop (a := 4*binaryCost n*M) tendsto_id)
    obtain ⟨Y,hy,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (h'.eventually (gt_mem_nhds (show L < 4*b by linarith)))).exists
    have hu := (((hh hy false).const_mul 4).sub ((hh hy true).const_mul 3)).add_const (4*binaryCost n*M/Y)
    have he' : 4 * pairIntegral Y w - 3 * pairIntegral Y w + 4*binaryCost n*M / Y < 4*b := by linarith
    filter_upwards [eventually_gt_atTop 0,hu.eventually (gt_mem_nhds he')] with X hx h
    linarith [(normalized_comparison hx hy hm w hw hb).2]

theorem planes_of_cut_integral (hn : 2 < n) {M L : ℝ} (hm : 0 ≤ M)
    (w : PlaneWeight n) (hw : ∀ W, 0 ≤ w W) (hb : ∀ W, |w W| ≤ M)
    (hc : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt (pairWeight w) p)
    (ht : Tendsto (fun Y => pairIntegral Y w) atTop (𝓝 L)) :
    Tendsto (normalizedSum n (primitiveWeight (ratWeight w))) atTop
      (𝓝 (L/4 / (realZetaNat (n-1) * realZetaNat n))) :=
  planes_of_lattice_limit hn hm (fun _ => hb _) (lattice_of_cut_integral hn.le hm w hw hb hc ht)

end
end Matrices
