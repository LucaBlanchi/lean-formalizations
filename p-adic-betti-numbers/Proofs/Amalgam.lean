module

public import Proofs.Branch
public import Proofs.Twist
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public noncomputable section

namespace PadicBetti.Power

open FreeGroup (of)
variable {I A G : Type} [Group G]

abbrev Gen (I A : Type) := Hub I A ⊕ I × Fin 4

def hIn : FreeGroup (Hub I A) →* FreeGroup (Gen I A) := FreeGroup.map Sum.inl
def lIn (i : I) : F →* FreeGroup (Gen I A) := FreeGroup.map fun j => .inr (i,j)

variable (e : I → FreeGroup A)

def rel (i : I) : FreeGroup (Gen I A) := hIn (branch e i V) * (lIn i V)⁻¹
abbrev rels := Set.range (rel e)
abbrev Γ := PresentedGroup (rels e)

def hub : FreeGroup (Hub I A) →* Γ e := (PresentedGroup.mk _).comp hIn
def leaf (i : I) : F →* Γ e := (PresentedGroup.mk _).comp (lIn i)

lemma common (i : I) : hub e (branch e i V) = leaf e i V :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨i,rfl⟩

def star [DecidableEq (Core I A)] : Star I (Hub I A) F (Γ e) where
  P := prefixing (suffix e)
  V := V
  branch := branch e
  mono := branch_inj e
  edge := edge e
  hub := hub e
  leaf := leaf e
  common := fun i => by rw [← edge e i,common]

lemma generated [DecidableEq (Core I A)] : (star e).generated := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,rfl⟩
  apply Subgroup.subset_closure
  rcases a with h|⟨i,j⟩
  · exact Or.inl ⟨of h,rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,of j,rfl⟩)

def assign (f : FreeGroup (Hub I A) →* G) (g : I → F →* G) : Gen I A → G :=
  Sum.elim (fun a => f (of a)) (fun z => g z.1 (of z.2))

lemma assign_h (f : FreeGroup (Hub I A) →* G) (g : I → F →* G) (x : FreeGroup (Hub I A)) :
    FreeGroup.lift (assign f g) (hIn x) = f x := by
  have he : (FreeGroup.lift (assign f g)).comp hIn = f := by
    ext a : 1; simp [hIn,assign]
  exact DFunLike.congr_fun he _

lemma assign_l (f : FreeGroup (Hub I A) →* G) (g : I → F →* G) (i : I) (x : F) :
    FreeGroup.lift (assign f g) (lIn i x) = g i x := by
  have he : (FreeGroup.lift (assign f g)).comp (lIn i) = g i := by
    ext a : 1; simp [lIn,assign]
  exact DFunLike.congr_fun he _

def glue (f : FreeGroup (Hub I A) →* G) (g : I → F →* G)
    (h : ∀ i, f (branch e i V) = g i V) : Γ e →* G :=
  PresentedGroup.toGroup (f:=assign f g) (by
    rintro _ ⟨i,rfl⟩
    rw [rel,map_mul,map_inv,assign_h,assign_l,h,mul_inv_cancel])

lemma glue_h (f : FreeGroup (Hub I A) →* G) (g : I → F →* G)
    (h : ∀ i, f (branch e i V) = g i V) (x : FreeGroup (Hub I A)) :
    glue e f g h (hub e x) = f x := by
  have he : (glue e f g h).comp (hub e) = f := by
    ext a : 1
    change glue e f g h (PresentedGroup.of (.inl a)) = _
    rw [glue,PresentedGroup.toGroup.of]; rfl
  exact DFunLike.congr_fun he _

lemma glue_l (f : FreeGroup (Hub I A) →* G) (g : I → F →* G)
    (h : ∀ i, f (branch e i V) = g i V) (i : I) (b : F) :
    glue e f g h (leaf e i b) = g i b := by
  have he : (glue e f g h).comp (leaf e i) = g i := by
    ext a : 1
    change glue e f g h (PresentedGroup.of (.inr (i,a))) = _
    rw [glue,PresentedGroup.toGroup.of]; rfl
  exact DFunLike.congr_fun he _

def rotated (n : ℕ) (i : I) : F →* FreeGroup (Hub I A) :=
  (MulAut.conj ((branch e i V)^n)).toMonoidHom.comp (branch e i)

def twist (n : ℕ) : Γ e →* FreeGroup (Hub I A) :=
  glue e (MonoidHom.id _) (rotated e n) (by
    intro i
    change branch e i V = (branch e i V)^n * _ * ((branch e i V)^n)⁻¹
    rw [← pow_succ, pow_succ',mul_inv_cancel_right])

theorem separates [DecidableEq (Hub I A)] [DecidableEq (Core I A)]
    {g : Γ e} (h : g ≠ 1) : ∀ᶠ n in Filter.atTop, twist e n g ≠ 1 := by
  refine (star e).survives (twist e) ?_ ?_ (generated e) h
  · intro n a; exact glue_h e _ _ _ a
  intro n i b
  change twist e n (leaf e i b) =
    (prefixing (suffix e)).W i ^ n * (branch e i b * ((prefixing (suffix e)).W i ^ n)⁻¹)
  rw [twist,glue_l,← edge e i]
  exact mul_assoc ((branch e i V)^n) (branch e i b) (((branch e i V)^n)⁻¹)

theorem embed {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P] [Countable (Γ e)] (χ : FreeGroup (Hub I A) →* P)
    (hc : Function.Injective χ) :
    ∃ θ : Γ e →* P, Function.Injective θ ∧ (∀ a, θ (hub e a) = χ a) ∧
      ∃ c : I → P, ∀ i b, θ (leaf e i b) = c i * (χ (branch e i b) * (c i)⁻¹) := by
  classical
  refine (star e).faithful (twist e) ?_ ?_ (generated e) χ hc
  · intro n a; exact glue_h e _ _ _ a
  intro n i b
  change twist e n (leaf e i b) =
    (prefixing (suffix e)).W i ^ n * (branch e i b * ((prefixing (suffix e)).W i ^ n)⁻¹)
  rw [twist,glue_l,← edge e i]
  exact mul_assoc ((branch e i V)^n) (branch e i b) (((branch e i V)^n)⁻¹)

end PadicBetti.Power
