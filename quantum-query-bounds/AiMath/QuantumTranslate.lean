module

public import AiMath.QuantumQueryBatchSequential
public import AiMath.QuantumQueryBatchUpperTransfer

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

theorem retained_expansion {n q : ℕ} (g : Cube n → ℂ) (hg : g ∈ fourierSpace n q) :
    ∃ w : RetainedFourier n q → ℂ, ∀ x, ∑ S, w S * (walsh S.val x : ℂ) = g x := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S,hS,rfl⟩ := hf
    let t : RetainedFourier n q := ⟨S,by simpa [cutoff] using hS⟩
    exact ⟨Pi.single t 1, by intro x; simp [Pi.single_apply,ite_mul,t]⟩
  | zero => exact ⟨0,by simp⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨v,hv⟩ := ihf
    obtain ⟨w,hw⟩ := ihg
    exact ⟨v+w, by intro x; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hv,hw]⟩
  | smul c f hf ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨c • v,by intro x; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hv]⟩

variable {ι : Type} [Fintype ι] {n q : ℕ}

noncomputable def translatedColumns (w : ι → RetainedFourier n q → ℂ) (c : ℝ) :
    Matrix (ι × Cube n) (RetainedFourier n q) ℂ :=
  fun j S => ((c:ℂ)*w j.1 S)*(walsh S.val j.2:ℂ)

theorem translated_orthogonal (w : ι → RetainedFourier n q → ℂ) (c : ℝ)
    (S T : RetainedFourier n q) (hst : S ≠ T) :
    ∑ j, star (translatedColumns w c j S)*translatedColumns w c j T = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  have hz : ∑ a : Cube n, (walsh S.val a:ℂ)*(walsh T.val a:ℂ) = 0 := by
    exact_mod_cast (walsh_orthogonality S.val T.val).trans
      (ite_eq_right (show S.val ≠ T.val from fun h => hst (Subtype.ext h)))
  calc
    _ = star ((c:ℂ)*w i S)*((c:ℂ)*w i T) *
        ∑ a : Cube n, (walsh S.val a:ℂ)*(walsh T.val a:ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [translatedColumns,star_mul]
      ring
    _ = 0 := by rw [hz,mul_zero]

theorem translated_state (ψ : Cube n → ι → ℂ) (w : ι → RetainedFourier n q → ℂ)
    (hw : ∀ i x, ∑ S, w i S * (walsh S.val x:ℂ) = ψ x i) (c : ℝ) (x : Cube n) :
    translatedColumns w c *ᵥ (fun S => (walsh S.val x:ℂ)) =
      fun j => (c:ℂ)*ψ (cubeTranslate j.2 x) j.1 := by
  funext j
  rw [← hw, Finset.mul_sum, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro S _
  simp only [translatedColumns,walsh_cubeTranslate,Complex.ofReal_mul]
  ring

noncomputable def control [DecidableEq ι] (G : Cube n → BinaryInstrument ι) : BinaryInstrument (ι × Cube n) :=
  ⟨blockDiagonal (fun a => (G a).zero),blockDiagonal (fun a => (G a).one),by
    rw [blockDiagonal_conjTranspose,blockDiagonal_conjTranspose,← blockDiagonal_mul,
      ← blockDiagonal_mul,← blockDiagonal_add,← blockDiagonal_one]
    congr 1
    funext a
    exact (G a).complete⟩

theorem translated_probability (W : Cube n → Matrix ι ι ℂ) (ψ : Cube n → ι → ℂ)
    (c : ℝ) (x : Cube n) :
    (∑ j, Complex.normSq ((blockDiagonal W *ᵥ
      (fun j => (c:ℂ)*ψ (cubeTranslate j.2 x) j.1)) j)) =
      ∑ a, c^2 * acceptance (W a) ψ (cubeTranslate a x) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  unfold acceptance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (blockDiagonal W *ᵥ (fun j => (c:ℂ)*ψ (cubeTranslate j.2 x) j.1)) (i,a) =
      (c:ℂ)*mixState (W a) ψ (cubeTranslate a x) i := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul,zero_mul,
      mixState,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_left_comm]
  rw [he,map_mul,Complex.normSq_ofReal,pow_two]

end AiMath.Quantum
