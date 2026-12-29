module

public import Proofs.Hull
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Filter Set
variable {ι J : Type} {a D : ℕ}

theorem reach_place (C : Cut J) (e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)) (w : ι → ℝ)
    (h : Reach C (e w)) : Reach (C.place e 0) w := by
  intro x
  filter_upwards [h (e x)] with u he
  change e (x + u • w - 0) ∈ C.beyond
  simpa using he

theorem deep_place (C : Cut J) (e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)) (w : ι → ℝ)
    (h : Deep C (e w)) : Deep (C.place e 0) w := by
  intro x
  filter_upwards [h (e x)] with u he
  exact reach_place _ _ _ (by simpa using he)

theorem Cross.base_nonempty [Fintype ι] {c : Cone} (S : Cross a c ι) (j : ℕ) :
    (S.raw j).base.Nonempty := by
  obtain ⟨y,_,_,h⟩ := S.axis
  obtain ⟨r,hy,hr⟩ := (h.and (eventually_gt_atTop 0)).exists
  have he := S.scale (show 0 ≤ (a:ℝ)^2 / r by positivity) (S.incl hy)
  rw [div_mul_cancel₀ _ hr.ne'] at he
  rw [S.base_eq,S.layer_eq]
  refine Set.Nonempty.image _ ⟨glue ((0:Fin j → ℝ),_),⟨?_,he⟩⟩
  intro i
  simp
  positivity

end EhrhartCaps
