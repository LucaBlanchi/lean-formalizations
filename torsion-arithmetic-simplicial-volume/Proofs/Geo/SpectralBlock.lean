module

public import Proofs.Geo.Smith

/-! Simultaneous diagonalization of the blocks of a filtered pairing. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

variable {B : Type*} [Fintype B] {U V : B → Type*}
  [∀ b, Fintype (U b)] [∀ b, Fintype (V b)]

def Pair (F : I → J → ℚ_[p]) (G : L → J → ℚ_[p]) (c : J → ℚ_[p]) : Matrix I L ℚ_[p] :=
  Matrix.of fun i j => ∑ x, F i x * (c x * G j x)

def combine (W : Matrix I L ℚ_[p]) (F : L → J → ℚ_[p]) (i : I) (x : J) :=
  ∑ l, W i l * F l x

omit [Fintype I] [Fintype J] in
lemma combine_norm (W : Matrix I L ℚ_[p]) (F : L → J → ℚ_[p]) (h : Small W)
    (e : ∀ i j, ‖F i j‖ ≤ 1) (i : I) (x : J) : ‖combine W F i x‖ ≤ 1 := by
  apply norm_sum_max _ _ zero_le_one
  intro l _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h _ _)).trans (e _ _)

omit [Fintype I] in
lemma combine_pair {I' : Type*} {L' : Type*} [Fintype L']
    (W : Matrix I L ℚ_[p]) (T : Matrix L' I' ℚ_[p])
    (F : L → J → ℚ_[p]) (G : L' → J → ℚ_[p]) (c : J → ℚ_[p]) :
    Pair (combine W F) (combine Tᵀ G) c = W * Pair F G c * T := by
  ext i j
  change (∑ x, (∑ a, W i a * F a x) * (c x * ∑ b, T b j * G b x)) = _
  simp only [mul_apply,Pair,of_apply,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl fun x _ => by ring

lemma blocks (D : ∀ b, Matrix (U b) (V b) ℚ_[p]) (r : B → ℝ)
    (deg : B → ℕ) (u : ∀ b, Mass (D b) (r b))
    (F : ∀ b, U b → J → ℚ_[p]) (G : ∀ b, V b → J → ℚ_[p]) (c : J → ℚ_[p])
    (hf : ∀ b i j, ‖F b i j‖ ≤ 1) (hg : ∀ b i j, ‖G b i j‖ ≤ 1)
    (a : ∀ b, Pair (F b) (G b) c = D b)
    (h : ∀ b d, deg b ≤ deg d → b ≠ d → Pair (F b) (G d) c = 0) :
    ∑ b, r b ≤ ∑ j, ‖c j‖ := by
  unfold Mass at u
  choose L inst z s t using u
  let : ∀ b, Fintype (L b) := inst
  choose W T hw ht e using fun b => (s b).extract
  let f (i : Σ b, L b) := combine (W i.1) (F i.1) i.2
  let g (i : Σ b, L b) := combine (T i.1)ᵀ (G i.1) i.2
  have b (x y : B) (i : L x) (j : L y) :
      matrixEval f g c ⟨x,i⟩ ⟨y,j⟩ = (W x * Pair (F x) (G y) c * T y) i j := by
    rw [←combine_pair]
    rfl
  have q : ∀ i j, deg i.1 ≤ deg j.1 → i ≠ j → matrixEval f g c i j = 0 := by
    rintro ⟨x,i⟩ ⟨y,j⟩ p t
    rw [b]
    by_cases w : x = y
    · subst y
      rw [a,e,diagonal_apply_ne _ (fun h : i = j => t (congrArg (Sigma.mk x) h))]
    rw [h x y p w,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply]
  have v := table_bound (p:=p) f g c (fun i => deg i.1)
    (fun i => combine_norm _ _ (hw _) (hf _) i.2)
    (fun i => combine_norm _ _ (fun x y => ht _ y x) (hg _) i.2) q
  rw [Fintype.sum_sigma] at v
  simpa only [b,a,e,diagonal_apply_eq,t] using v

end Spectrum

end CapVolume
