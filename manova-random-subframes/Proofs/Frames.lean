module

public import Proofs.FourthExact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Tight (γ : ℝ) (F : Matrix κ ι ℂ) : Prop :=
  (γ:ℂ) • (F * Fᴴ) = 1 ∧ ∀ i, (Fᴴ * F) i i = 1

def gram (γ : ℝ) (F : Matrix κ ι ℂ) := (γ:ℂ) • (Fᴴ * F)

def coherence (F : Matrix κ ι ℂ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else ‖(Fᴴ * F) i j‖^4) / Fintype.card ι

def sample (γ : ℝ) (F : Matrix κ ι ℂ) (b : Bits ι) :=
  (γ:ℂ) • (F * mask 0 b * Fᴴ)

def moment (γ p : ℝ) (F : Matrix κ ι ℂ) (r : ℕ) :=
  mean p (fun b => trace ((sample γ F b - (p:ℂ) • (1:Mat κ))^r)) / Fintype.card κ

variable {F : Matrix κ ι ℂ} {γ : ℝ}

omit [DecidableEq ι] in
theorem Tight.flat (hf : Tight γ F) : Flat γ (gram γ F) := by
  refine ⟨by simp [gram],?_,fun i => by simp [gram,hf.2 i]⟩
  have hh : (γ:ℂ) • (F * Fᴴ * F) = F := by rw [←Matrix.smul_mul,hf.1,Matrix.one_mul]
  rw [gram,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,←Matrix.mul_assoc F,←Matrix.mul_smul,
    hh]

omit [DecidableEq ι] in
theorem Tight.aspect (hf : Tight γ F) : (Fintype.card ι:ℂ)*γ = Fintype.card κ := by
  have he := congrArg trace hf.1
  rw [trace_smul,trace_mul_comm,trace_one,smul_eq_mul] at he
  simpa [trace,hf.2,mul_comm] using he

theorem Tight.offEnergy (hf : Tight γ F) (hg : 0 ≤ γ) :
    energy (off γ (gram γ F)) = γ^4*(Fintype.card ι:ℝ)*coherence F := by
  cases isEmpty_or_nonempty ι with
  | inl he => simp [energy]
  | inr he =>
    have hn : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [coherence,mul_assoc,mul_div_cancel₀ _ hn,energy,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h,off_diag hf.flat]
    simp [off,gram,h,one_apply_ne h,abs_of_nonneg hg,mul_pow]

theorem Tight.shift (hf : Tight γ F) (p : ℝ) (b : Bits ι) :
    sample γ F b - (p:ℂ) • (1:Mat κ) = (γ:ℂ) • (F * mask p b * Fᴴ) := by
  have he : mask p b = mask 0 b - (p:ℂ) • (1:Mat ι) := by
    ext i j
    by_cases h : i=j
    · subst j;cases hh : b i <;> simp [mask,bit,hh]
    simp [mask,diagonal_apply_ne _ h,one_apply_ne h]
  rw [he,Matrix.mul_sub,Matrix.sub_mul,smul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_comm,hf.1]
  rfl

theorem rectangular_moment (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (r : ℕ) :
    trace ((A*B)^(r+1)) = trace ((B*A)^(r+1)) := by
  have he : (A*B)^r * A = A * (B*A)^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,pow_succ (B*A),← Matrix.mul_assoc ((A*B)^r) A,
        ih,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [pow_succ,←Matrix.mul_assoc,he,trace_mul_comm,←Matrix.mul_assoc,←pow_succ']

theorem Tight.trace (hf : Tight γ F) (p : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    moment γ p F r = centered p (gram γ F) r / Fintype.card κ := by
  cases r with
  | zero => omega
  | succ r =>
    unfold moment centered Alternating
    congr 2
    funext b
    rw [hf.shift,gram,←Matrix.smul_mul,←Matrix.smul_mul,rectangular_moment]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]

end ManovaMoments
