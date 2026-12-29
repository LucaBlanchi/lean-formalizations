module

public import Proofs.Blocks
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Set

structure Cut (ι : Type) where
  region : Set (ι → ℝ)
  height : (ι → ℝ) → ℝ
  convex : Convex ℝ region
  affine (x y : ι → ℝ) (u v : ℝ) : u+v=1 →
    height (u • x + v • y) = u * height x + v * height y

namespace Cut

variable {ι J : Type} (C : Cut ι)
def cap := {x ∈ C.region | C.height x ≤ 0}
def base := {x ∈ C.region | C.height x = 0}
def beyond := {x ∈ C.region | 0 < C.height x}

theorem base_subset : C.base ⊆ C.cap := fun _ h => ⟨h.1,h.2.le⟩

theorem conv : Convex ℝ C.cap := by
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ u v hu hv he
  refine ⟨C.convex hx hy hu hv he,?_⟩
  rw [C.affine _ _ _ _ he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu h) (mul_nonpos_of_nonneg_of_nonpos hv k)

theorem beyond_convex : Convex ℝ C.beyond := by
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩ u v hu hv he
  refine ⟨C.convex hx hy hu hv he,?_⟩
  rw [C.affine _ _ _ _ he]
  rcases hu.eq_or_lt with rfl|e
  · simpa [show v=1 by linarith] using k
  · exact add_pos_of_pos_of_nonneg (mul_pos e h) (mul_nonneg hv k.le)

theorem disjoint_beyond : Disjoint C.cap C.beyond :=
  disjoint_left.mpr fun _ h k => k.2.not_ge h.2

end Cut
end EhrhartCaps
