module

public import Proofs.Single.Transpose

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {H K A Y : Type} [Group H] [Fintype H] [Field K]
variable (σ : A → H)

variable [Fintype Y]

theorem test (F : Y → Expr Unit A) (f : H → K) :
    (∀ g ∈ (action K σ F).range, dot f g = 0) ↔
      (∀ y, Expr.eval (Expr.trans K σ) (fun _ => f) (F y) = 0) := by
  constructor
  · intro h y
    apply dot_zero
    intro g
    have hu := h _ ⟨Pi.single y g,rfl⟩
    rw [column_dot] at hu
    rw [sum_eq_single y] at hu
    · simpa using hu
    · intro z _ hzy; simp [Pi.single_eq_of_ne hzy,dot]
    · simp
  rintro h _ ⟨g,rfl⟩
  rw [column_dot]
  simp [h,dot]

omit [Group H] in
theorem orth_rank (W V : Submodule K (H → K))
    (h : ∀ f, f ∈ V ↔ ∀ g ∈ W, dot f g = 0) :
    finrank K W + finrank K V = Fintype.card H := by
  let L : (H → K) →ₗ[K] Dual K (H → K) :=
    { toFun := fun f =>
        { toFun := dot f
          map_add' := by intros; simp [dot,mul_add,sum_add_distrib]
          map_smul' := by intros; simp [dot,mul_left_comm,Finset.mul_sum] }
      map_add' := by
        intro f g; apply LinearMap.ext; intro z
        change dot (f+g) z = dot f z + dot g z
        simp [dot,add_mul,sum_add_distrib]
      map_smul' := by
        intro c f; apply LinearMap.ext; intro z
        change dot (c • f) z = c * dot f z
        simp [dot,mul_assoc,Finset.mul_sum] }
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro f hf
    apply dot_zero
    intro g
    exact DFunLike.congr_fun hf g
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hi
  have hm : V.map L = W.dualAnnihilator := by
    ext x
    obtain ⟨f,rfl⟩ := hs x
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨y,hy,hyf⟩; obtain rfl := hi hyf; exact (h _).mp hy
    intro hy; exact ⟨f,(h f).mpr hy,rfl⟩
  rw [(V.equivMapOfInjective L hi).finrank_eq,hm,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,finrank_pi]

end PadicBetti.Single
