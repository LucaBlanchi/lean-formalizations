module

public import Proofs.Cochain

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical

variable {X T K Q : Type} [Field K] [Group Q]
  {R : Set (FreeGroup (X ⊕ T))} {S : Set (Expr X T)}
  {ρ : T → Q} {π : PresentedGroup R →* Q}

/-- A realization of a linear system in degree one. The indexing of
translates also accommodates extra letters mapped to the identity. -/
def Realizes (S : Set (Expr X T)) (K : Type) [Field K] (ρ : T → Q)
    (R : Set (FreeGroup (X ⊕ T))) : Prop :=
  ∀ (f : X → Q → K) (F : FreeGroup (X ⊕ T) →* Lift K Q),
    (∀ x, F (FreeGroup.of (.inl x)) = Lift.up (f x)) →
    (∀ t, (F (FreeGroup.of (.inr t))).base = ρ t) →
    ((∀ w ∈ R, F w = 1) ↔ f ∈ Expr.sol S (Expr.trans K ρ))

theorem bare (S : Set (Expr X T)) (K : Type) [Field K] (ρ : T → Q) :
    Realizes S K ρ (Expr.word '' S) := by
  intro f F hx ht
  change _ ↔ ∀ e ∈ S, Expr.eval _ _ e = 0
  rw [Set.forall_mem_image]
  simp only [Expr.linearize _ F f ρ hx ht,Lift.up_iff]

variable (h : Realizes S K ρ R)
  (hx : ∀ x, π (.of (.inl x)) = 1)
  (ht : ∀ t, π (.of (.inr t)) = ρ t)
include h hx ht

theorem satisfies (d : crossed K π) :
    (fun x => d.val (.of (.inl x))) ∈ Expr.sol S (Expr.trans K ρ) := by
  let F := (Lift.ofCrossed d).comp (PresentedGroup.mk R)
  apply (h _ F (by intro x; change Lift.mk (π (.of _)) _ = _; rw [hx]; rfl) ht).mp
  intro w hw
  simp only [F,MonoidHom.comp_apply,PresentedGroup.one_of_mem hw,map_one]

theorem extend_solution (f : Expr.sol S (Expr.trans K ρ)) (g : T → Q → K) :
    ∃ d : crossed K π, (∀ x, d.val (.of (.inl x)) = f.val x) ∧
      (∀ t, d.val (.of (.inr t)) = g t) := by
  let a : X ⊕ T → Lift K Q := Sum.elim (fun x => Lift.up (f.val x)) (fun t => ⟨ρ t,g t⟩)
  have rel : ∀ w ∈ R, FreeGroup.lift a w = 1 :=
    (h f.val (FreeGroup.lift a) (by intro x; rw [FreeGroup.lift_apply_of]; rfl)
      (by intro x; rw [FreeGroup.lift_apply_of]; rfl)).mpr f.property
  have e : (Lift.down K Q).comp (PresentedGroup.toGroup rel) = π := by
    apply PresentedGroup.ext
    rintro (x|t) <;> simp only [MonoidHom.comp_apply,PresentedGroup.toGroup.of,hx,ht] <;> rfl
  refine ⟨Lift.asCrossed _ e,?_,?_⟩
  · intro x
    change (PresentedGroup.toGroup rel (.of _)).fibre = _
    rw [PresentedGroup.toGroup.of]
    rfl
  · intro t
    change (PresentedGroup.toGroup rel (.of _)).fibre = _
    rw [PresentedGroup.toGroup.of]
    rfl

omit h hx ht in
theorem crossed_ext (d e : crossed K π)
    (hd : ∀ x, d.val (.of (.inl x)) = e.val (.of (.inl x)))
    (he : ∀ t, d.val (.of (.inr t)) = e.val (.of (.inr t))) : d=e := by
  have H : Lift.ofCrossed d = Lift.ofCrossed e := by
    apply PresentedGroup.ext
    rintro (x|t)
    · exact congrArg (Lift.mk _) (hd x)
    · exact congrArg (Lift.mk _) (he t)
  exact Subtype.ext (funext fun x => congrArg Lift.fibre (DFunLike.congr_fun H x))

def dataEquiv (h : Realizes S K ρ R)
    (hx : ∀ x, π (.of (.inl x)) = 1) (ht : ∀ t, π (.of (.inr t)) = ρ t) :
    crossed K π ≃ₗ[K] Expr.sol S (Expr.trans K ρ) × (T → Q → K) := by
  refine LinearEquiv.ofBijective
    (⟨⟨fun d => (⟨_,satisfies h hx ht d⟩,fun t => d.val (.of (.inr t))),by intros; rfl⟩,
      by intros; rfl⟩ : crossed K π →ₗ[K] Expr.sol S (Expr.trans K ρ) × (T → Q → K)) ?_
  constructor
  · intro d e hde
    exact crossed_ext d e (congrFun (congrArg (fun z => z.1.val) hde))
      (congrFun (congrArg Prod.snd hde))
  · rintro ⟨f,g⟩
    obtain ⟨d,hf,hg⟩ := extend_solution h hx ht f g
    exact ⟨d,Prod.ext (Subtype.ext (funext hf)) (funext hg)⟩

theorem formula [Fintype X] [Fintype T] [Fintype Q] (hs : Function.Surjective π) :
    bettiOne K π.ker + Fintype.card Q =
      Module.finrank K (Expr.sol S (Expr.trans K ρ)) + Fintype.card T * Fintype.card Q + 1 := by
  let E := dataEquiv h hx ht
  let J := shapiro K π hs
  have : Module.Finite K (crossed K π) := Module.Finite.equiv E.symm
  have : Module.Finite K (first K π.ker × (Q → K)) := Module.Finite.equiv J
  have : Module.Finite K (first K π.ker) :=
    Module.Finite.of_surjective (LinearMap.fst K _ (Q → K)) LinearMap.fst_surjective
  have e := J.finrank_eq.symm
  have e' := E.finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,Module.finrank_pi] at e
  rw [Module.finrank_prod,Module.finrank_pi_fintype] at e'
  simpa [e',Module.finrank_pi,bettiOne] using e

end PadicBetti.Covers
