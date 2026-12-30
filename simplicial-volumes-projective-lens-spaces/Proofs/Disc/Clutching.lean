module

public import Proofs.Disc.Chart

/-! Clutching on the equator is the r-th power map. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open scoped ComplexConjugate

lemma equator_weight {x : Sphere 4} (e : ((hopf x).val 1).re = 0) :
    unitZ true x = (hopf x).val 0 * unitZ false x := by
  have t := hopf_height true x
  change ((hopf x).val 1).re = ‖axisZ true x‖^2 - ‖axisZ false x‖^2 at t
  rw [e] at t
  have h := axis_sum true x
  change ‖axisZ true x‖^2 + ‖axisZ false x‖^2 = 1 at h
  have v : ‖axisZ false x‖^2 = 1/2 := by linarith
  have g : ‖axisZ true x‖ = ‖axisZ false x‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (by linarith)
  have f : (hopf x).val 0 = 2 * axisZ true x * conj (axisZ false x) := hopf_lon true x
  have u : axisZ false x * conj (axisZ false x) = 1/2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,v];norm_num
  rw [unitZ,unitZ,g,f,←mul_div_assoc]
  congr 1
  linear_combination -2 * axisZ true x * u

lemma transitionD {d : Disc r} (e : ((foot r d).val 1).re = 0) :
    fibreD r true d = (foot r d).val 0 ^ r * fibreD r false d := by
  have h : foot r d ∈ hemi true := e.ge
  obtain ⟨t,x,rfl⟩ := radial_rep h
  obtain ⟨y,rfl⟩ := πL_surj _ x
  change (t.val:ℂ) * unitZ true y ^ r = (hopf y).val 0 ^ r * ((t.val:ℂ) * unitZ false y ^ r)
  rw [equator_weight e,mul_pow,mul_left_comm]

lemma clutched (r : ℕ) [NeZero r] : Clutched r :=
  ⟨foot r,fibreD r,fun j => ⟨chartD r j,fun x => ⟨rfl,rfl,rim_iff_norm x.property⟩⟩,
    fun _ e => transitionD e⟩

end CyclicBar.Geo
