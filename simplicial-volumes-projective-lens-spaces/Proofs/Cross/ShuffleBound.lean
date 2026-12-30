module

public import Proofs.Cross.Products

/-! Support and mass bounds for the singular shuffle. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

open Stair

lemma card_join_cell (x : Sing X (m+1)) (y : Sing Y (n+1)) :
    (joinChains (A:=A) i (cell x) (cell y)).support.card ≤ (m+n).choose n := by
  let ω (c : Sc A (X × Y) i) := c.support.card
  have t (w : List (Fin (m+1) × Fin (n+1))) : ω (land i x y w) ≤ 1 := by
    unfold land
    split
    · exact card_cell _
    simp [ω]
  rw [join_cell,extCell]
  simpa only [smul_eq_mul,mul_one] using stairs_bound ω (fun a => by simp [ω])
    card_add _ _ t id id

lemma card_join (x : Sc A X (m+1)) (y : Sc A Y (n+1)) :
    (joinChains i x y).support.card ≤ x.support.card * y.support.card * (m+n).choose n := by
  rw [mul_assoc]
  refine card_linear ((joinChains (X:=X) i).flip y) _ ?_ x
  intro u
  exact card_linear (joinChains i (cell u)) _ (fun v => card_join_cell u v) y

variable {D : Type} [NormedField D]

lemma size_add_le (x y : Sc D X n) : size (x+y) ≤ size x + size y := by
  simpa [Fin.sum_univ_two] using size_le_sum univ (![x,y] : Fin 2 → Sc D X n)

lemma size_join_cell (x : Sing X (m+1)) (y : Sing Y (n+1)) :
    size (joinChains (A:=D) i (cell x) (cell y)) ≤ (m+n).choose n := by
  have t (w : List (Fin (m+1) × Fin (n+1))) : size (land (A:=D) i x y w) ≤ 1 := by
    unfold land
    split
    · rename_i e
      simpa using (size_smul_cell (grid x y (w.get ∘ Fin.cast e.symm)) (1:D)).le
    simp [size]
  rw [join_cell,extCell]
  simpa only [nsmul_eq_mul,mul_one] using stairs_bound size (fun a => by simp [size])
    size_add_le _ _ t id id

lemma size_linear (g : Sc D X n →ₗ[D] Sc D Y m) {b : ℝ} (t : ∀ x, size (g (cell x)) ≤ b)
    (x : Sc D X n) : size (g x) ≤ size x * b := by
  calc
    _ = size (∑ i ∈ x.support, g (x i • cell i)) := by rw [←map_sum,expand_sum]
    _ ≤ _ := by
      conv_rhs => rw [size,sum_mul]
      refine (size_le_sum _ _).trans (sum_le_sum ?_)
      intro i _
      rw [map_smul,size_scalar]
      exact mul_le_mul_of_nonneg_left (t i) (norm_nonneg _)

lemma size_join (x : Sc D X (m+1)) (y : Sc D Y (n+1)) :
    size (joinChains i x y) ≤ size x * size y * (m+n).choose n := by
  rw [mul_assoc]
  refine size_linear ((joinChains (X:=X) i).flip y) (fun u => ?_) x
  exact size_linear (joinChains i (cell u)) (fun v => size_join_cell u v) y

end CyclicBar.Geo
