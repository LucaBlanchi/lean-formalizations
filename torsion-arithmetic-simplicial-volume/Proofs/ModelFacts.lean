module

public import Proofs.Models

@[expose] public section
open Matrix
namespace BoundaryMinors

variable {F X : Type*} {I : Type} [Fintype I] {A A' : Type} [Ring A] [Ring A']
  {B : Matrix X F ℤ} {w : X → ℤ} {s : I → X} {x : I → A}

theorem Cycle.map (h : Cycle B s x) (φ : A →+* A') : Cycle B s (φ ∘ x) := by
  intro f
  simpa [Function.comp_def] using congrArg φ (h f)

theorem Fundamental.map (h : Fundamental B w s x) (φ : A →+* A') :
    Fundamental B w s (φ ∘ x) := by
  exact ⟨h.1.map φ, by simpa [Function.comp_def] using congrArg φ h.2⟩

theorem Fundamental.pull (φ : A →+* A') (hφ : Function.Injective φ)
    (h : Fundamental B w s (φ ∘ x)) : Fundamental B w s x := by
  constructor
  · intro f
    apply hφ
    simpa [Function.comp_def] using h.1 f
  · apply hφ
    simpa [Function.comp_def] using h.2

theorem Fundamental.scale (h : Cycle B s x) (y : A)
    (hy : y * ∑ i, x i * (w (s i) : A) = 1) :
    Fundamental B w s (fun i => y * x i) := by
  constructor
  · intro f
    simp only [mul_assoc, ← Finset.mul_sum,h f,mul_zero]
  · simpa only [mul_assoc, ← Finset.mul_sum] using hy

theorem retain_sum {S : Finset I} (a : I → A) (e : ∀ i ∉ S, a i = 0) :
    ∑ i : S, a i = ∑ i, a i := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl) a]
  exact Finset.sum_subset (Finset.subset_univ S) (fun i _ h => e i h)

theorem Fundamental.retain (h : Fundamental B w s x) {S : Finset I} (e : ∀ i ∉ S, x i = 0) :
    Fundamental B w (fun i : S => s i) (fun i : S => x i) := by
  constructor
  · intro f
    rw [retain_sum (S:=S) (fun i => x i * (B (s i) f : A)) (fun i hi => by rw [e i hi,zero_mul])]
    exact h.1 f
  · rw [retain_sum (S:=S) (fun i => x i * (w (s i) : A)) (fun i hi => by rw [e i hi,zero_mul])]
    exact h.2

theorem Lower.weaken [Norm A] {a b : ℝ} (h : Lower B w A a) (l : b ≤ a) : Lower B w A b :=
  fun _ _ e => l.trans (h _ _ e)

end BoundaryMinors
