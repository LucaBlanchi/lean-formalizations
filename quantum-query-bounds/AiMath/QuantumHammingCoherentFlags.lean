module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators ComplexConjugate
noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

def flaggedEvolution (U : ℕ → E →ₗ[ℂ] E) (initial : E) : ℕ → E
  | 0 => initial
  | k+1 => U k (flaggedEvolution U initial k)

def flaggedAmplitude (a : ℕ → J → ℝ) (k : ℕ) (j : J) : ℝ :=
  ∏ i∈Finset.range k, a i j

/-- Retaining old flags prevents failed histories from reentering the
all-pass subspace. This exact linear-algebra induction does not condition or
renormalize the physical state. -/
theorem flaggedEvolution_projection (U P : ℕ → E →ₗ[ℂ] E)
    (states : ℕ → J → E) (coeff : J → ℝ) (a : ℕ → J → ℝ)
    (initial : E) (T : ℕ)
    (hstart : P 0 initial=∑ j, (coeff j:ℂ) • states 0 j)
    (hkeep : ∀ k<T, ∀ v, P (k+1) (U k v)=P (k+1) (U k (P k v)))
    (hstep : ∀ k<T, ∀ j, P (k+1) (U k (states k j))=
      (a k j:ℂ) • states (k+1) j) :
    P T (flaggedEvolution U initial T)=
      ∑ j, ((coeff j*flaggedAmplitude a T j:ℝ):ℂ) • states T j := by
  induction T with
  | zero => simpa [flaggedEvolution,flaggedAmplitude] using hstart
  | succ T ih =>
    have hi := ih (fun k hk => hkeep k (by omega)) (fun k hk => hstep k (by omega))
    rw [flaggedEvolution,hkeep T (by omega),hi]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hstep T (by omega),smul_smul]
    congr 1
    simp only [flaggedAmplitude,Finset.prod_range_succ,Complex.ofReal_mul]
    ring

/-- The accepted amplitudes determine the overlap of the complete normalized
physical state with the ideal packet. Failure histories remain present. -/
theorem coherent_packet_overlap (basis : J → E) (hbasis : Orthonormal ℂ basis)
    (coeff amplitude : J → ℝ) (actual : E) (P : E →ₗ[ℂ] E)
    (hself : ∀ u v, inner ℂ (P u) v=inner ℂ u (P v))
    (hpass : ∀ j, P (basis j)=basis j)
    (hactual : P actual=∑ j, ((coeff j*amplitude j:ℝ):ℂ) • basis j) :
    inner ℂ actual (∑ j, (coeff j:ℂ) • basis j)=
      ((∑ j, (coeff j)^2*amplitude j:ℝ):ℂ) := by
  have hPideal : P (∑ j, (coeff j:ℂ) • basis j)=∑ j, (coeff j:ℂ) • basis j := by
    simp only [map_sum,map_smul,hpass]
  calc
    _ = inner ℂ actual (P (∑ j, (coeff j:ℂ) • basis j)) := by rw [hPideal]
    _ = inner ℂ (P actual) (∑ j, (coeff j:ℂ) • basis j) := (hself _ _).symm
    _ = _ := by
      rw [hactual,hbasis.inner_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul,Complex.conj_ofReal]
      ring

theorem coherent_packet_distance (basis : J → E) (hbasis : Orthonormal ℂ basis)
    (coeff amplitude : J → ℝ) (actual : E) (P : E →ₗ[ℂ] E)
    (hself : ∀ u v, inner ℂ (P u) v=inner ℂ u (P v))
    (hpass : ∀ j, P (basis j)=basis j)
    (hactual : P actual=∑ j, ((coeff j*amplitude j:ℝ):ℂ) • basis j)
    (hnorm : ‖actual‖=1) (hmass : ∑ j, (coeff j)^2=1) :
    ‖actual-(∑ j, (coeff j:ℂ) • basis j)‖^2=
      2*∑ j, (coeff j)^2*(1-amplitude j) := by
  have hoverlap := coherent_packet_overlap basis hbasis coeff amplitude actual P hself hpass hactual
  have hreal (r:ℝ) : RCLike.re (r:ℂ)=r := rfl
  have hi : ‖∑ j, (coeff j:ℂ) • basis j‖^2=1 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, hbasis.inner_sum]
    simpa only [map_sum,Complex.conj_ofReal,←Complex.ofReal_mul,←Complex.ofReal_pow,hreal,←pow_two] using hmass
  rw [@norm_sub_sq ℂ E,hnorm,hi,hoverlap]
  simp only [hreal,one_pow]
  have he : (∑ j, (coeff j)^2*(1-amplitude j))=
      (∑ j, (coeff j)^2)-(∑ j, (coeff j)^2*amplitude j) := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [he,hmass]
  ring

theorem coherent_packet_distance_le (basis : J → E) (hbasis : Orthonormal ℂ basis)
    (coeff amplitude : J → ℝ) (actual : E) (P : E →ₗ[ℂ] E)
    (hself : ∀ u v, inner ℂ (P u) v=inner ℂ u (P v))
    (hpass : ∀ j, P (basis j)=basis j)
    (hactual : P actual=∑ j, ((coeff j*amplitude j:ℝ):ℂ) • basis j)
    (hnorm : ‖actual‖=1) (hmass : ∑ j, (coeff j)^2=1)
    (B : ℝ) (hdef : ∀ j, 1-amplitude j≤B) :
    ‖actual-(∑ j, (coeff j:ℂ) • basis j)‖^2≤2*B := by
  rw [coherent_packet_distance basis hbasis coeff amplitude actual P hself hpass hactual hnorm hmass]
  calc
    _ ≤ 2*∑ j, (coeff j)^2*B := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdef j) (sq_nonneg _))
    _ = _ := by rw [←Finset.sum_mul,hmass]; ring

#print axioms flaggedEvolution_projection
#print axioms coherent_packet_overlap
#print axioms coherent_packet_distance
#print axioms coherent_packet_distance_le
end
end AiMath.Quantum.Hamming
