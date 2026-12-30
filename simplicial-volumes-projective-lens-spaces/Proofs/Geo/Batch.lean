module

public import Proofs.Geo.Exterior

/-! Integer weighted families and composition by substitution. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G L K : Type}

structure Batch (G : Type) where
  index : Type
  [finite : Fintype index]
  coeff : index → ℤ
  word : index → G

attribute [instance] Batch.finite

namespace Batch

def apply (B : Batch G) (f : G → ℤ) := ∑ i, B.coeff i * f (B.word i)

def empty (G : Type) : Batch G := ⟨Empty,Empty.elim,Empty.elim⟩

def point (x : G) : Batch G := ⟨Unit,fun _ => 1,fun _ => x⟩

def add (B C : Batch G) : Batch G :=
  ⟨B.index ⊕ C.index,Sum.elim B.coeff C.coeff,Sum.elim B.word C.word⟩

def scale (a : ℤ) (B : Batch G) : Batch G :=
  ⟨B.index,fun i => a*B.coeff i,B.word⟩

def map (g : G → L) (B : Batch G) : Batch L := ⟨B.index,B.coeff,g ∘ B.word⟩

def bind (B : Batch G) (C : G → Batch L) : Batch L :=
  ⟨Σ i, (C (B.word i)).index,fun z => B.coeff z.1 * (C (B.word z.1)).coeff z.2,
    fun z => (C (B.word z.1)).word z.2⟩

variable (B C : Batch G) (f g : G → ℤ)

lemma linear : (apply B (f+g)) = apply B f + apply B g := by
  simp [apply,mul_add,sum_add_distrib]

lemma sub : apply B (f-g) = apply B f - apply B g := by
  simp [apply,mul_sub,sum_sub_distrib]

lemma factor (a : ℤ) : apply B (fun w => a * f w) = a * apply B f := by
  simp [apply,mul_sum,mul_left_comm a]

@[simp] lemma apply_zero : apply B 0 = 0 := by simp [apply]

@[simp] lemma apply_neg : apply B (-f) = -apply B f := by simp [apply,sum_neg_distrib]

@[simp] lemma apply_empty : apply (empty G) f = 0 := by unfold apply empty; simp

@[simp] lemma apply_point (x : G) : apply (point x) f = f x := by unfold apply point; simp

@[simp] lemma apply_add : apply (add B C) f = apply B f + apply C f := by
  unfold apply add; simp [Fintype.sum_sum_type]

@[simp] lemma apply_scale (a : ℤ) : apply (scale a B) f = a * apply B f := by
  unfold apply scale; simp [mul_sum,mul_assoc]

@[simp] lemma apply_map (g : G → L) (f : L → ℤ) : apply (map g B) f = apply B (f ∘ g) := rfl

@[simp] lemma apply_bind (C : G → Batch L) (f : L → ℤ) :
    apply (bind B C) f = apply B (fun x => apply (C x) f) := by
  unfold apply bind; simp [Fintype.sum_sigma,mul_sum,mul_assoc]

def satisfies (B : Batch G) (P : G → Prop) := ∀ i, P (B.word i)

lemma congr {P : G → Prop} (h : satisfies B P) (e : ∀ x, P x → f x = g x) :
    apply B f = apply B g := sum_congr rfl fun i _ => by rw [e _ (h i)]

lemma sat_bind {P : G → Prop} {Q : L → Prop} (C : G → Batch L)
    (b : satisfies B P) (c : ∀ x, P x → satisfies (C x) Q) : satisfies (bind B C) Q :=
  fun i => c _ (b i.1) i.2

end Batch

structure Fee where
  val : ℤ → ℝ
  pos : ∀ x, 0 ≤ val x
  small : ∀ x, val x ≤ 1
  sub : ∀ x y, val (x*y) ≤ val x * val y

namespace Batch
variable (ω : Fee) (B C : Batch G)

def fee (ω : Fee) (B : Batch G) := ∑ i, ω.val (B.coeff i)

lemma nn : 0 ≤ B.fee ω := sum_nonneg fun _ _ => ω.pos _

@[simp] lemma fee_empty : fee ω (empty G) = 0 := by unfold fee empty; simp

@[simp] lemma fee_point (x : G) : fee ω (point x) ≤ 1 := by unfold fee point; simpa using ω.small 1

@[simp] lemma fee_add : fee ω (add B C) = fee ω B + fee ω C := by
  unfold fee add; simp [Fintype.sum_sum_type]

lemma fee_scale (a : ℤ) : fee ω (scale a B) ≤ ω.val a * fee ω B := by
  rw [fee,fee,mul_sum];exact sum_le_sum fun i _ => ω.sub _ _

lemma fee_mono (a : ℤ) : fee ω (scale a B) ≤ fee ω B :=
  (fee_scale ω B a).trans (mul_le_of_le_one_left (B.nn ω) (ω.small _))

@[simp] lemma fee_map (g : G → L) : fee ω (map g B) = fee ω B := rfl

lemma fee_bind (C : G → Batch L) {P : G → Prop} (b : satisfies B P) {t : ℝ}
    (c : ∀ x, P x → fee ω (C x) ≤ t) : fee ω (bind B C) ≤ fee ω B * t := by
  unfold fee bind
  rw [Fintype.sum_sigma,sum_mul]
  apply sum_le_sum
  intro i _
  exact (fee_scale ω (C (B.word i)) (B.coeff i)).trans
    (mul_le_mul_of_nonneg_left (c _ (b i)) (ω.pos _))

end Batch

end CyclicBar.Geo
