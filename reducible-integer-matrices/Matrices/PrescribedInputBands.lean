module

public import Matrices.PrescribedBandPower
public import Matrices.PrescribedTypeOrbital
public import Matrices.PrescribedInputCoefficients

@[expose] public section
namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Polynomial Filter Factors
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem testRadius_ge {n : ℕ} (hn : 0<n) {T : ℝ} (hT : 0≤T) : T≤testRadius n T := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : (1:ℝ)≤(n+1)*n*(n+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn') (by linarith)
  calc
    T = 1*T := (one_mul _).symm
    _ ≤ ((n+1)*n*(n+1))*T := mul_le_mul_of_nonneg_right hp hT
    _ = _ := by unfold testRadius;ring
namespace Factors
local instance inputBand_irred {n r : ℕ} (F : Factors n r) (i : Fin r) :
    Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
theorem input_chainBand (n c : ℕ) :
    ∃ R : ℝ,0≤R ∧ ∀ᶠ T : ℝ in atTop,∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
      (_z : F.Inputs w T) (g : Layers (F.dims w)),
      (∀ i,Representative (orderIndex (F.p (primary w i))) (g i)) →
      ∀ x : ∀ i,AdelicGL (F.activeField w i) (length w i),
      Bands (F.dims w) (detCost n*T^c) (liftedLayers (F.activeIndices w) g x) →
      x∈Inv.inv ⁻¹' Set.pi Set.univ (fun i => adelicPrincipalDomain (F.activeField w i) (length w i)) →
      ∀ i,x i∈chainBand (F.activeField w i) (length w i) R (testRadius n T) := by
  let R : ℝ := (c+1:ℕ)+(inputDegreeBudget n*n:ℕ)
  refine ⟨R,by dsimp [R];positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (detCost n) (2*n+2:ℝ)))] with T ht
  intro r F w z g hg x hb hx i
  have hT : 1≤T := (le_max_left _ _).trans ht
  have hD : detCost n≤T := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hN : 2*n+2≤T := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hd : F.dims w i≤n :=
    (Finset.single_le_sum (f:=F.dims w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (inputs_size z)
  have hn : 0<n := (F.dims_pos w i).trans_le hd
  have hS : T≤testRadius n T := testRadius_ge hn (zero_le_one.trans hT)
  have hS1 : 1≤testRadius n T := hT.trans hS
  have hSi : 0<testRadius n T := zero_lt_one.trans_le hS1
  have hwidth : detCost n*T^c ≤ (testRadius n T)^((c+1:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact (detCost_power (zero_le_one.trans hT) hD).trans (pow_le_pow_left₀ (zero_le_one.trans hT) hS _)
  have hband := Bands.power hSi hwidth hb i
  have hq : orderIndex (F.p (primary w i))≠0 :=
    (orderIndex_pos (F.monic _) (F.integral _)).ne'
  have hqT : (orderIndex (F.p (primary w i)):ℝ) ≤ (testRadius n T)^inputDegreeBudget n :=
    (F.input_index w z _ hN).trans (pow_le_pow_left₀ (zero_le_one.trans hT) hS _)
  have hcell : x i∈centralizerCell (F.activeField w i) (length w i) := hx i (Set.mem_univ _)
  exact layer_chainBand_transfer (F.activeIndices w i) hS1 hd hq hqT (hg i) hcell hband.1 hband.2
end Factors
end
end Matrices.Prescribed
