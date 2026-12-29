module
public import Proofs.Central
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Commute.Basic

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Function
variable {F B K : Type*} [Group F] [Group B] [Group K]
variable (p : F →* B)

abbrev relations := ⁅(⊤ : Subgroup F), p.ker⁆

abbrev Cover := F ⧸ relations p

def proj : F →* Cover p := QuotientGroup.mk' _

theorem proj_onto : Surjective (proj p) := QuotientGroup.mk'_surjective _

def descend : Cover p →* B :=
  QuotientGroup.lift _ p (Subgroup.commutator_le_right _ _)

@[simp] theorem descend_proj (x : F) : descend p (proj p x) = p x := rfl

def cover (hp : Surjective p) : Central (Cover p) B where
  π := descend p
  onto b := by
    obtain ⟨x,rfl⟩ := hp b
    exact ⟨proj p x,rfl⟩
  central := by
    intro x hx
    obtain ⟨a,rfl⟩ := proj_onto p x
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨b,rfl⟩ := proj_onto p y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff (N := relations p) _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (show a ∈ p.ker from hx))

theorem descend_factor (f : F →* K) (h : ∀ a ∈ p.ker, ∀ b, Commute (f b) (f a)) :
    ∃ t : Cover p →* K, ∀ x, t (proj p x) = f x := by
  have he : relations p ≤ f.ker := by
    apply Subgroup.commutator_le.mpr
    intro b _ a ha
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact h a ha b
  exact ⟨QuotientGroup.lift _ f he,fun _ => rfl⟩

def combine (x y : F →* K) (h : ∀ a b, Commute (x a) (y b)) : F →* K where
  toFun a := x a * y a
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul,mul_assoc]
    rw [(h b a).left_comm]

theorem commute_gen {S : Set F} (gen : Subgroup.closure S = ⊤)
    (x : F →* K) (y : K) (h : ∀ a ∈ S, Commute (x a) y) (a : F) : Commute (x a) y := by
  have ha : a ∈ Subgroup.closure S := by rw [gen]; trivial
  induction ha using Subgroup.closure_induction with
  | mem a ha => exact h _ ha
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂
  | inv _ _ h => rwa [map_inv,Commute.inv_left_iff]

theorem commute_all {S : Set F} (gen : Subgroup.closure S = ⊤)
    (x y : F →* K) (h : ∀ a ∈ S, ∀ b ∈ S, Commute (x a) (y b)) :
    ∀ a b, Commute (x a) (y b) :=
  fun a b => commute_gen gen x _ (fun c hc => (commute_gen gen y _ (fun d hd =>
    (h c hc d hd).symm) b).symm) a

end DiagonalAmalgam
