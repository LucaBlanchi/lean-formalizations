module

public import Proofs.ConvexLawRayCompare
public import Proofs.ConvexLawDifference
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
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable {m : Option ℕ}

structure Valid (n : ℕ) (p : ℝ) (m : Option ℕ) : Prop where
  hp : 0 < p
  hq : p < 1
  count : ∀ k, m=some k → (n:ℝ)*p=k

def meanN (p : ℝ) (m : Option ℕ) (X : Bits ι → ℝ) :=
  (match m with
   | none => E p X
   | some k => ave (fun S => X (bitsOf S)) k) / (Fintype.card ι:ℝ)

def obs (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (f : ℝ → ℝ) :=
  meanN p m (fun b => sampleTest F f b)

def active (p : ℝ) (m : Option ℕ) (F : Matrix κ ι ℂ) (f : ℝ → ℝ) :=
  (obs p m F f - (1-p)*f 0)/p

def gapTerm (error : Bool) (m : Option ℕ) (γ p ρ e : ℝ) (F : Matrix κ ι ℂ) :=
  match m with
  | none => if error then mmseGap p ρ e F else capGap γ p ρ e F
  | some k => if error then uniformErasure k (((Real.sqrt ρ:ℝ):ℂ) • F) - (1-e)
      else logLaw γ p e - uniformCapacity k F ρ

def response (p : ℝ) (m : Option ℕ) (γ : ℝ) (V : Matrix κ ι ℂ) (d : κ → ℝ) (f : ℝ → ℝ) :=
  meanN p m (fun b => score γ V d f b)

variable {X Y : Bits ι → ℝ}

theorem mean_add (p : ℝ) (m : Option ℕ) (X Y : Bits ι → ℝ) :
    meanN p m (fun b => X b+Y b) = meanN p m X+meanN p m Y := by
  cases m <;> simp [meanN,E_add,ave,sum_add_distrib,add_div]

theorem mean_sub (p : ℝ) (m : Option ℕ) (X Y : Bits ι → ℝ) :
    meanN p m (fun b => X b-Y b) = meanN p m X-meanN p m Y := by
  cases m <;> simp [meanN,E_sub,ave,sum_sub_distrib,sub_div]

theorem mean_mul (p : ℝ) (m : Option ℕ) (c : ℝ) (X : Bits ι → ℝ) :
    meanN p m (fun b => c*X b) = c*meanN p m X := by
  cases m <;> simp [meanN,E_mul,ave,←Finset.mul_sum,mul_div_assoc]

variable [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
include hv

omit [DecidableEq ι] in
theorem Valid.size {k : ℕ} (he : m=some k) : k ≤ Fintype.card ι := by
  exact_mod_cast (show (k:ℝ) ≤ Fintype.card ι by
    rw [←hv.count k he];exact mul_le_of_le_one_right (by positivity) hv.hq.le)

theorem Valid.const (c : ℝ) :
    meanN p m (fun _ : Bits ι => c) = c/Fintype.card ι := by
  cases m with
  | none => simp [meanN,E_const]
  | some k =>
    have hk := (layer_pos (hv.size (k:=k) rfl)).ne'
    simp [meanN,ave,mul_comm _ c,mul_div_cancel_right₀ _ hk]

theorem Valid.mono (h : ∀ b, X b ≤ Y b) : meanN p m X ≤ meanN p m Y := by
  unfold meanN
  apply div_le_div_of_nonneg_right _ (by positivity)
  cases m with
  | none => exact E_mono ⟨hv.hp.le,hv.hq.le⟩ h
  | some k =>
    exact div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => h _)) (by positivity)

theorem Valid.bound (h : ∀ b, |X b| ≤ Fintype.card ι*K) : |meanN p m X| ≤ K := by
  rw [abs_le]
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have h1 := hv.mono (X:=fun _ => -(Fintype.card ι*K)) (Y:=X)
    (fun b => (abs_le.mp (h b)).1)
  have h2 := hv.mono (X:=X) (Y:=fun _ => Fintype.card ι*K)
    (fun b => (abs_le.mp (h b)).2)
  rw [hv.const,neg_div,mul_div_cancel_left₀ _ hn.ne'] at h1
  rw [hv.const,mul_div_cancel_left₀ _ hn.ne'] at h2
  exact ⟨h1,h2⟩

end ConvexLaw

end ManovaMoments
