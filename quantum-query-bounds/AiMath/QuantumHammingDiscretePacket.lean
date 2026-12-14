module

public import AiMath.QuantumHammingPacketSampling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
open scoped ContDiff
namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

def discretePacketProfile (N : ℕ) (ell x : ℝ) : ℝ :=
  packetBump (x/ell)/Real.sqrt (packetSampleMass N ell)

theorem packetSampleMass_pos {N : ℕ} {ell : ℝ} (hell : 8≤ell)
    (hN : 2*ell<(N:ℝ)) : 0<packetSampleMass N ell := by
  have hh := packetSampleMass_lower hell hN
  linarith

theorem discretePacketProfile_smooth (N : ℕ) (ell : ℝ) :
    ContDiff ℝ ∞ (discretePacketProfile N ell) :=
  (packetBump_smooth.comp (contDiff_id.div_const ell)).div_const _

theorem discretePacketProfile_mass {N : ℕ} {ell : ℝ} (hell : 8≤ell)
    (hN : 2*ell<(N:ℝ)) :
    (∑ j : Fin N, (discretePacketProfile N ell (j.val:ℝ))^2)=1 := by
  have hp := packetSampleMass_pos hell hN
  have hs := Real.sq_sqrt hp.le
  simp_rw [discretePacketProfile,div_pow,hs]
  rw [← Finset.sum_div]
  change packetSampleMass N ell/packetSampleMass N ell=1
  exact div_self hp.ne'

theorem discretePacketProfile_band {N : ℕ} {ell x : ℝ} (hell : 0<ell)
    (hne : discretePacketProfile N ell x≠0) : ell≤x ∧ x≤2*ell := by
  have hφ : packetBump (x/ell)≠0 := by
    intro hz
    apply hne
    simp [discretePacketProfile,hz]
  have hb := packetBump_band _ hφ
  constructor
  · have hh := (le_div_iff₀ hell).mp hb.1
    linarith
  · exact (div_le_iff₀ hell).mp hb.2

theorem packetBump_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ i≤m, ∀ x : ℝ, |iteratedDeriv i packetBump x|≤C := by
  obtain ⟨C,hC,hbound⟩ := packetBump_hasCompactSupport.exists_bound_iteratedFDeriv
    packetBump_smooth m
  refine ⟨C,hC,?_⟩
  intro i hi x
  have hh := hbound i hi x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hh
  exact hh

/-- Exact jets of the actual discretely normalized initial profile. The
normalizing mass is independent of the evaluation coordinate. -/
theorem discretePacketProfile_iteratedDeriv (N i : ℕ) (ell x : ℝ) :
    iteratedDeriv i (discretePacketProfile N ell) x =
      (1/ell)^i*iteratedDeriv i packetBump (x/ell)/
        Real.sqrt (packetSampleMass N ell) := by
  unfold discretePacketProfile
  rw [iteratedDeriv_div_const]
  have hh := congrFun
    (iteratedDeriv_comp_const_mul
      (packetBump_smooth.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) (1/ell)) x
  simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using
    congrArg (fun z : ℝ => z/Real.sqrt (packetSampleMass N ell)) hh

/-- Every fixed jet has the expected power of the packet scale, with the
exact discrete normalization rather than an asymptotic Riemann sum. -/
theorem discretePacketProfile_jet_bound {N i : ℕ} {ell C x : ℝ}
    (hell : 8 ≤ ell) (hN : 2*ell < (N:ℝ))
    (hC : ∀ z, |iteratedDeriv i packetBump z| ≤ C) :
    |iteratedDeriv i (discretePacketProfile N ell) x| ≤
      C/(ell^i*Real.sqrt (ell/8)) := by
  have hp : 0 < ell := by linarith
  have hmass := packetSampleMass_lower hell hN
  have hroot := Real.sqrt_le_sqrt hmass
  have hs : 0 < Real.sqrt (ell/8) := Real.sqrt_pos.2 (by positivity)
  have hsmass : 0 < Real.sqrt (packetSampleMass N ell) :=
    Real.sqrt_pos.2 (packetSampleMass_pos hell hN)
  have hCpos : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [discretePacketProfile_iteratedDeriv,abs_div,abs_mul,abs_pow,
    abs_of_pos (by positivity : 0 < 1/ell),abs_of_pos hsmass]
  calc
    _ ≤ (1/ell)^i*C/Real.sqrt (packetSampleMass N ell) := by
      gcongr
      exact hC _
    _ ≤ (1/ell)^i*C/Real.sqrt (ell/8) :=
      div_le_div_of_nonneg_left (by positivity) hs hroot
    _ = _ := by ring

#print axioms discretePacketProfile_mass
#print axioms packetBump_derivative_bound
#print axioms discretePacketProfile_iteratedDeriv
#print axioms discretePacketProfile_jet_bound
end
end AiMath.Quantum.Hamming
