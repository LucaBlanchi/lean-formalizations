module
public import Proofs.Quotients

@[expose] public section
noncomputable section
namespace WordTests
open Function
variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]
variable {s r : ℕ}

def joint (G H : Type) [Group G] [Group H] (s : ℕ) :
    FreeGroup (Fin s) →* ((Fin s → G) → G) × ((Fin s → H) → H) :=
  FreeGroup.lift (fun i => (fun x => x i,fun x => x i))

theorem common (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (s : ℕ) :
    ∃ (U : Type) (_ : Group U) (_ : Finite U)
      (j : FreeGroup (Fin s) →* U)
      (g : (Fin s → G) → U →* G) (h : (Fin s → H) → U →* H),
      Surjective j ∧ (∀ x, (g x).comp j = FreeGroup.lift x) ∧
        ∀ x, (h x).comp j = FreeGroup.lift x := by
  let t := joint G H s
  refine ⟨t.range,inferInstance,inferInstance,t.rangeRestrict,
    fun x => (Pi.evalMonoidHom (fun _ : Fin s → G => G) x).comp
      ((MonoidHom.fst _ _).comp t.range.subtype),
    fun x => (Pi.evalMonoidHom (fun _ : Fin s → H => H) x).comp
      ((MonoidHom.snd _ _).comp t.range.subtype),t.rangeRestrict_surjective,?_,?_⟩
  · intro x
    apply FreeGroup.ext_hom
    intro i
    change (joint G H s (FreeGroup.of i)).1 x = _
    simp [joint]
  · intro x
    apply FreeGroup.ext_hom
    intro i
    change (joint G H s (FreeGroup.of i)).2 x = _
    simp [joint]

theorem range_eq {p : U →* G} {j : FreeGroup (Fin s) →* U} (hj : Surjective j)
    {x : Fin s → G} (h : p.comp j = FreeGroup.lift x) :
    p.range = (FreeGroup.lift x).range := by
  ext a
  rw [← h]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨w,rfl⟩ := hj u
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨j w,rfl⟩

variable [Finite U] [Finite Q] [Finite G] [Finite H]

def statistic (G Q : Type) [Group G] [Group Q] [Finite G] (r s : ℕ) :=
  avg (fun x : Fin s → G => score r Q (FreeGroup.lift x).range)

def probe (U : Type) [Group U] [Finite U] (f : (Fin r → Q) → ℝ) (w : Fin r → U) :=
  total fun q : Epi U Q => f (lift r q.val w)

theorem extraction (j : FreeGroup (Fin s) →* U) (hj : Surjective j)
    (g : (Fin s → G) → U →* G) (hg : ∀ x, (g x).comp j = FreeGroup.lift x)
    {f : (Fin r → Q) → ℝ} (hf : Cancels f) :
    avg (fun w => avg (fun x => δ (lift r (g x) w)) * probe U f w) =
    statistic G Q r s * f 1 := by
  unfold statistic
  simp only [← avg_mul]
  rw [avg_comm]
  apply avg_congr
  intro x
  rw [← range_eq hj (hg x)]
  exact epi_average _ hf

theorem finite_statistic (h : ∀ w : Words s r, prob G w = prob H w)
    (vis : Visible r Q) : statistic G Q r s = statistic H Q r s := by
  obtain ⟨f,hf,hc⟩ := vis
  obtain ⟨U,gu,fu,j,g,k,hj,hg,hk⟩ := common G H s
  have e (w : Fin r → U) :
      avg (fun x => δ (lift r (g x) w)) = avg (fun y => δ (lift r (k y) w)) := by
    obtain ⟨v,rfl⟩ := lift_onto hj r w
    have eq {A : Type} [Group A] (x : U →* A) :
        lift r x (lift r j v) = lift r (x.comp j) v := rfl
    simp only [eq,hg,hk]
    exact h v
  apply mul_right_cancel₀ hf
  rw [← extraction j hj g hg hc,← extraction j hj k hk hc]
  simp only [e]

end WordTests
