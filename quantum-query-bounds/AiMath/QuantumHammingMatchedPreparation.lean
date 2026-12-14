module

public import AiMath.QuantumHammingAmplificationExact
public import AiMath.QuantumHammingAmplificationCount

@[expose] public section

set_option maxRecDepth 3000
namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- A fixed capped physical step with positive accepted amplitude and
quadratic deficit. Only the error guarantee uses the true bias; neither the
program nor its query count depends on a successful estimate. -/
theorem matched_preparation_program (n:ℕ) (hn:0<n) (m:ℕ)
    (c βhat s a η:ℝ) (hc:0<c) (hc1:c≤1) (hhat:c≤βhat)
    (hs:0≤s) (hsC:s≤c/2) (ha:a^2+(s/βhat)^2=1)
    (hη:0≤η) (hηC:η≤c/4)
    (hcenter:(2*(m:ℝ)+1)*Real.arcsin s=Real.pi/2)
    (hNs:(2*(m:ℝ)+1)*s≤Real.pi/2) :
    ∃P:BitUnitaryWord n (PreparationPort n),P.queries=2*m+1 ∧
      ∀x j (hj:j<min (colorSet x false).card (colorSet x true).card),
      |radialBeta n j x-βhat|≤η→
      ∃z:EuclideanSpace ℂ (PreparationPort n),∃amp:ℝ,
        P.run x (canonicalWordEmbedding hn (preparationRadialState n j x false true))=
          canonicalWordEmbedding hn z ∧
        predProj (preparationSuccessPredicate n) z=
          (amp:ℂ) •preparationRadialState n (j+1) x true false ∧
        0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2 := by
  obtain ⟨P,hP,hPr⟩:=preparationAmplified_word_exists n hn a (s/βhat) ha m
  refine ⟨P,hP,fun x j hj hclose=>?_⟩
  let β:=radialBeta n j x
  let θ:=Real.arcsin (s*β/βhat)
  let amp:=Real.sin ((2*(m:ℝ)+1)*θ)
  let z:EuclideanSpace ℂ (PreparationPort n):=
    (preparationGrover n a (s/βhat) ha x)^[m]
      (preparationA n a (s/βhat) ha x (preparationRadialState n j x false true))
  have hh:0<βhat:=lt_of_lt_of_le hc hhat
  have hb0:0≤s/βhat:=div_nonneg hs hh.le
  have hb1:s/βhat≤(1/2:ℝ) :=(div_le_iff₀ hh).2 (by linarith)
  have hβ0:0≤β:=(radialBeta_pos n j x hj).le
  have hβ1:β≤1 :=by
    have he:=radialMu_sq_add_beta_sq n j x hj
    have hm:=sq_nonneg (radialMu n j x)
    dsimp [β]
    nlinarith
  have hbound:0≤s*β/βhat ∧s*β/βhat≤(1/2:ℝ) :=by
    have he:s*β/βhat=β*(s/βhat) :=by ring
    rw [he]
    constructor
    · exact mul_nonneg hβ0 hb0
    · exact le_trans (mul_le_mul_of_nonneg_right hβ1 hb0) (by simpa using hb1)
  have hsin:β*(s/βhat)=Real.sin θ :=by
    dsimp [θ]
    rw [Real.sin_arcsin (by linarith [hbound.1]) (by linarith [hbound.2])]
    ring
  have hcos:Real.cos θ≠0 :=by
    dsimp [θ]
    rw [Real.cos_arcsin]
    exact (Real.sqrt_pos.2 (by nlinarith [hbound.1,hbound.2])).ne'
  have hproj:=preparationAmplified_projection n j x a (s/βhat) ha hj θ hsin hcos m
  have hdef:=matched_amplification_deficit
    (show 0<2*(m:ℝ)+1 by positivity) hc hc1 hs hsC hhat hη hηC hclose hcenter hNs
  refine ⟨z,amp,hPr x _,?_,?_⟩
  · exact hproj
  · exact hdef

/-- The count and ancillary amplitudes are chosen explicitly from known
parameters. In particular, all premises concerning phase matching and
ancilla normalization in the preceding lemma are discharged here. -/
theorem matched_preparation_exists (n:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4) :
    ∃m:ℕ,∀βhat:ℝ,c≤βhat→
      ∃P:BitUnitaryWord n (PreparationPort n),P.queries=2*m+1 ∧
        ∀x j (hj:j<min (colorSet x false).card (colorSet x true).card),
        |radialBeta n j x-βhat|≤η→
        ∃z:EuclideanSpace ℂ (PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn (preparationRadialState n j x false true))=
            canonicalWordEmbedding hn z ∧
          predProj (preparationSuccessPredicate n) z=
            (amp:ℂ) •preparationRadialState n (j+1) x true false ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2 := by
  obtain ⟨m,hN,hs,hsC,hcenter,hNs⟩:=exists_matched_odd_amplification hc hc1
  refine ⟨m,fun βhat hhat=>?_⟩
  let s:=Real.sin (Real.pi/(2*(2*(m:ℝ)+1)))
  have hh:0<βhat:=lt_of_lt_of_le hc hhat
  have hb0:0≤s/βhat:=div_nonneg hs.le hh.le
  have hb1:s/βhat≤(1/2:ℝ):=(div_le_iff₀ hh).2 (by linarith)
  have hrad:0≤1-(s/βhat)^2 :=by nlinarith
  have ha:(Real.sqrt (1-(s/βhat)^2))^2+(s/βhat)^2=1 :=by
    rw [Real.sq_sqrt hrad]
    ring
  exact matched_preparation_program n hn m c βhat s (Real.sqrt (1-(s/βhat)^2)) η
    hc hc1 hhat hs.le hsC ha hη hηC hcenter hNs

#print axioms matched_preparation_program
#print axioms matched_preparation_exists
end AiMath.Quantum.Hamming
