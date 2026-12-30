module

public import Proofs.Height
public import Proofs.SurfaceBase

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical
variable {G H : Type} [Group G] [Group H]
def Detects (G : Type) [Group G] :=
  ∃ c : G → G → ℝ, (∀ x y, |c x y| ≤ 1) ∧
    (∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)) ∧
    ¬ ∃ f : G → ℝ, ∀ x y, c x y = f (x*y) - f x - f y

open Surface

lemma coc_bound (x y : Circle) : |coc x y| ≤ 1 := by
  obtain ⟨hl,hu⟩ := near (sec x) (sec y)
  have he : (height (sec x) : ℝ) + height (sec y) ≤ height (sec x * sec y) := by exact_mod_cast hl
  have hf : (height (sec x * sec y) : ℝ) ≤ height (sec x) + (height (sec y) : ℝ) + 1 := by
    exact_mod_cast hu
  rw [coc,abs_le]; constructor <;> linarith

lemma coc_identity (x y z : Circle) : coc x y + coc (x*y) z = coc y z + coc x (y*z) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective translations x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective translations y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective translations z
  change coc (project x) (project y) + coc (project x * project y) (project z) =
    coc (project y) (project z) + coc (project x) (project y * project z)
  rw [← map_mul,← map_mul,formula,formula,formula,formula,mul_assoc]
  ring

abbrev six : List (Fin 3) := [0,1,2]
abbrev Sigma := Closed six

def pair (i : Fin 3) : Lift × Lift :=
  if i = 1 then (MulAut.conj turn D,MulAut.conj turn T) else (D,T)

def chart (s : Bool) : Piece (Fin 3) →* Lift :=
  FreeGroup.lift (Sum.elim (fun i => if s then (pair i).2 else (pair i).1)
    (fun i => if s then (pair i).1 else (pair i).2))

lemma arc (i : Fin 3) : chart false (handle i) = if i = 1 then MulAut.conj turn T else T := by
  by_cases h : i = 1
  · have he := congrArg (MulAut.conj turn) transvection
    simp only [map_mul,map_inv] at he
    simpa [chart,handle,x,y,pair,h] using he
  simpa [chart,handle,x,y,pair,h] using transvection

lemma arc_inv (i : Fin 3) : chart true (handle i) = (chart false (handle i))⁻¹ := by
  simp [chart,handle,x,y,mul_assoc]

lemma rim_left : chart false (rim six) = turn := by
  simpa [rim,six,arc,←mul_assoc] using lifted

lemma rim_right : chart true (rim six) = turn⁻¹ := by
  rw [← rim_left]
  simp [rim,six,arc_inv,arc,mul_assoc]

def record (s : Bool) := project.comp (chart s)

lemma identified : record false (rim six) = record true (rim six) := by
  rw [record,record,MonoidHom.comp_apply,MonoidHom.comp_apply,rim_left,rim_right,map_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,turn_turn,proj_z])

def action : Sigma →* Circle := glue (rim six) record identified

lemma follows (s : Bool) (x : Piece (Fin 3)) :
    action (Surface.side (rim six) s x) = project (chart s x) := glue_side _ _ _ _ _

lemma additive_rim (f : Piece (Fin 3) → ℝ) (hf : ∀ x y, f (x*y) = f x + f y) :
    f (rim six) = 0 := by
  have h0 : f 1 = 0 := by have := hf 1 1; simp at this; exact this
  have inv (x) : f x⁻¹ = - f x := by
    have := hf x x⁻¹
    rw [mul_inv_cancel,h0] at this
    linarith
  have h (i) : f (handle i) = 0 := by
    rw [handle,hf,hf,hf,inv,inv]; ring
  simp [rim,six,hf,h]

theorem detects_sigma : Detects Sigma := by
  refine ⟨fun x y => coc (action x) (action y),fun _ _ => coc_bound _ _,
    fun x y z => by dsimp only; rw [map_mul,map_mul,coc_identity],?_⟩
  rintro ⟨f,h⟩
  have e (s : Bool) : (height (chart s (rim six)) : ℝ) - f (Surface.side (rim six) s (rim six)) = 0 := by
    apply additive_rim (fun x => (height (chart s x) : ℝ) - f (Surface.side (rim six) s x))
    intro x y
    have hh := h (Surface.side (rim six) s x) (Surface.side (rim six) s y)
    dsimp only at hh
    rw [follows,follows,formula,← map_mul] at hh
    rw [map_mul (Surface.side _ _)]; linarith
  have e₁ := e false
  have e₂ := e true
  rw [rim_left,Surface.side_eq (Subgroup.mem_zpowers _) false true] at e₁
  rw [rim_right] at e₂
  have he : turn = z 1 * turn⁻¹ := by rw [← turn_turn,mul_inv_cancel_right]
  have hh : height turn = 1 + height turn⁻¹ := (congrArg height he).trans (floor_shift _ _)
  have he' : (height turn : ℝ) = 1 + (height turn⁻¹ : ℝ) := by exact_mod_cast hh
  linarith

end ProfiniteFibres.Euler
