module

public import Proofs.ProjectiveDefs
public import Proofs.ProjectiveSimplex

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

@[ext] structure Lift (n m : ℕ) where
  v : Body m → Vec n
  cont : Continuous v
  nz : ∀ t, v t ≠ 0

namespace Lift

def point (s : Lift n m) (t : Body m) : Space n := ray (s.v t) (s.nz t)

def down (s : Lift n m) : singular n _⦋m⦌ :=
  ((TopCat.of (Space n)).toSSetObjEquiv _).symm
    ⟨s.point, (proj_cont _ s.cont s.nz).subtype_mk _⟩

theorem down_eq {s w : Lift n m} :
    s.down = w.down ↔ ∀ t, proj (s.v t) = proj (w.v t) := by
  constructor
  · intro h t
    unfold down at h
    exact congrArg Subtype.val (DFunLike.congr_fun (Equiv.injective _ h) t)
  · intro h
    apply Equiv.injective ((TopCat.of (Space n)).toSSetObjEquiv _)
    rw [down, down, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun t => Subtype.ext (h t)

def restrict (s : Lift n m) (f : Fin (k+1) → Fin (m+1)) : Lift n k :=
  ⟨fun x => s.v (StdSimplex.map f x), s.cont.comp (StdSimplex.continuous_map _ _),
    fun _ => s.nz _⟩

theorem restrict_down (s : Lift n m) (f : ⦋k⦌ ⟶ ⦋m⦌) :
    (singular n).map f.op s.down = (s.restrict f.toOrderHom).down := by
  unfold down
  rw [TopCat.toSSetObjEquiv_symm_naturality]
  rfl

theorem restrict_restrict (s : Lift n m) (f : Fin (k+1) → Fin (m+1))
    {l : ℕ} (g : Fin (l+1) → Fin (k+1)) :
    (s.restrict f).restrict g = s.restrict (f ∘ g) := by
  apply Lift.ext
  funext t
  change s.v (StdSimplex.map f (StdSimplex.map g t)) = _
  rw [← StdSimplex.map_comp]
  rfl

theorem sqrt_ratio {s w : Lift n m} (h : s.down = w.down) :
    ∃ r : Body m → ℂ, Continuous r ∧ (∀ t, r t ≠ 0) ∧ ∀ t, s.v t = r t ^ 2 • w.v t := by
  have hn := fun t => proj_ratio_ne (s.nz t) (down_eq.mp h t)
  have hc : Continuous fun t => ratio (s.v t) (w.v t) :=
    ((w.cont.inner w.cont).inv₀ (fun t => inner_self_ne_zero.mpr (w.nz t))).mul
      (w.cont.inner s.cont)
  obtain ⟨r, hr, he⟩ := sqrt_cont _ hc hn
  refine ⟨r,hr,fun t hz => hn t (by rw [← he, hz, zero_pow (by decide : 2 ≠ (0:ℕ))]), ?_⟩
  intro t
  rw [he, proj_ratio (s.nz t) (down_eq.mp h t)]

end Lift

end
end CapVolume.Projective
