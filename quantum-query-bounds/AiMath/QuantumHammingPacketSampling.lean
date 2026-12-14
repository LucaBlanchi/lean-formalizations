module

public import AiMath.QuantumHammingPacketBumpBounds
public import AiMath.QuantumHammingGridBound
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

set_option maxHeartbeats 600000
namespace AiMath.Quantum.Hamming
open scoped BigOperators
noncomputable section

def packetSampleMass (N : ℕ) (ell : ℝ) : ℝ :=
  ∑ j : Fin N, (packetBump ((j.val:ℝ)/ell))^2

theorem packetSampleMass_upper {N : ℕ} {ell : ℝ} (hell : 1≤ell) :
    packetSampleMass N ell ≤ 2*ell := by
  have hp : 0<ell := by linarith
  have hband : ∀ x : ℝ, packetBump (x/ell)≠0 → ell≤x ∧ x≤2*ell := by
    intro x hx
    have hb := packetBump_band _ hx
    constructor
    · have h := (le_div_iff₀ hp).mp hb.1
      linarith
    · exact (div_le_iff₀ hp).mp hb.2
  have hbound : ∀ x : ℝ, |packetBump (x/ell)|≤1 := by
    intro x
    rw [abs_of_nonneg (packetBump_nonneg _)]
    exact packetBump_le_one _
  have hh := shifted_grid_square_sum_le (N:=N) (σ:=0)
    (show ell≤2*ell by linarith) (by norm_num : (0:ℝ)≤1) hband hbound
  simp only [add_zero,one_pow,mul_one] at hh
  change packetSampleMass N ell≤_ at hh
  linarith

theorem packetSampleMass_lower {N : ℕ} {ell : ℝ} (hell : 8≤ell)
    (hN : 2*ell < (N:ℝ)) : ell/8 ≤ packetSampleMass N ell := by
  classical
  have hp : 0<ell := by linarith
  let a : ℝ := 11*ell/8
  let b : ℝ := 13*ell/8
  let l : ℕ := ⌈a⌉₊
  let u : ℕ := ⌊b⌋₊
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hlA : a≤(l:ℝ) := Nat.le_ceil a
  have hlB : (l:ℝ)<a+1 := Nat.ceil_lt_add_one ha
  have huA : (u:ℝ)≤b := Nat.floor_le hb
  have huB : b<(u:ℝ)+1 := Nat.lt_floor_add_one b
  have hluR : (l:ℝ)≤u := by dsimp [a,b] at *; linarith
  have hlu : l≤u := by exact_mod_cast hluR
  have huNR : (u:ℝ)<N := by dsimp [b] at huA; linarith
  have huN : u<N := by exact_mod_cast huNR
  have hlN : l<N := lt_of_le_of_lt hlu huN
  let lo : Fin N := ⟨l,hlN⟩
  let hi : Fin N := ⟨u,huN⟩
  let S := Finset.Icc lo hi
  have hplateau : ∀ j ∈ S, packetBump ((j.val:ℝ)/ell)=1 := by
    intro j hj
    have hh := Finset.mem_Icc.mp hj
    have hnL : l≤j.val := hh.1
    have hnU : j.val≤u := hh.2
    have hjL : (l:ℝ)≤j.val := by exact_mod_cast hnL
    have hjU : (j.val:ℝ)≤u := by exact_mod_cast hnU
    apply packetBump_plateau
    constructor
    · apply (le_div_iff₀ hp).2
      dsimp [a] at hlA
      linarith
    · apply (div_le_iff₀ hp).2
      dsimp [b] at huA
      linarith
  have hcount : (S.card:ℝ)=(u:ℝ)+1-l := by
    have hNat : S.card=u+1-l := Fin.card_Icc lo hi
    simp only [hNat,Nat.cast_sub (show l≤u+1 by omega),Nat.cast_add,Nat.cast_one]
  have hcountLower : ell/8 ≤ (S.card:ℝ) := by
    rw [hcount]
    dsimp [a,b] at hlB huB
    linarith
  have hsum : (∑ j ∈ S, (packetBump ((j.val:ℝ)/ell))^2)=(S.card:ℝ) := by
    calc
      _ = ∑ j ∈ S, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hplateau j hj]
        norm_num
      _ = _ := by simp
  calc
    _ ≤ (S.card:ℝ) := hcountLower
    _ = ∑ j ∈ S, (packetBump ((j.val:ℝ)/ell))^2 := hsum.symm
    _ ≤ ∑ j : Fin N, (packetBump ((j.val:ℝ)/ell))^2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
    _ = _ := rfl

#print axioms packetSampleMass_upper
#print axioms packetSampleMass_lower
end
end AiMath.Quantum.Hamming
