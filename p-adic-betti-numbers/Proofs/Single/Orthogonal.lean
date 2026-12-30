module

public import Proofs.Single.Slice

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K : Type} [Group Q] [Field K]

def rot (K : Type) [Field K] (q : Q) : End K (Q → K) :=
  Expr.trans K id q

@[simp] theorem rot_apply (q : Q) (f : Q → K) (x : Q) :
    rot K q f x = f (x*q) := rfl
@[simp] theorem rot_one (f : Q → K) : rot K (1 : Q) f = f := by ext; simp
theorem rot_rot (a b : Q) (f : Q → K) : rot K a (rot K b f) = rot K (a*b) f :=
  funext fun _ => congrArg f (mul_assoc ..)

variable [Fintype Q]

def dot (f g : Q → K) := ∑ x, f x * g x

omit [Group Q] in
theorem dot_zero {f : Q → K} (h : ∀ g, dot f g = 0) : f = 0 := by
  ext x
  simpa [dot,Pi.single_apply] using h (Pi.single x 1)

theorem dot_rot (a : Q) (f g : Q → K) :
    dot (rot K a f) g = dot f (rot K a⁻¹ g) := by
  simpa [dot] using (Equiv.sum_comp (Equiv.mulRight a⁻¹) (fun x => f (x*a) * g x)).symm

theorem dot_mean (H : Subgroup Q) (f g : Q → K) :
    dot (mean K H f) g = dot f (mean K H g) := by
  unfold dot
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc,mul_left_comm (f _) (Nat.card H : K)⁻¹,
    sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset Q)),← Equiv.sum_comp (Equiv.inv H)]
  apply sum_congr rfl
  intro h _
  simp only [Equiv.inv_apply,InvMemClass.coe_inv,← mul_sum]
  congr 1
  exact dot_rot h.val⁻¹ f g |>.trans (by rw [inv_inv]; rfl)

theorem dot_cut (a : Slice Q) (f g : Q → K) : dot (Slice.cut K a f) g = dot f (Slice.cut K a g) := by
  simp only [Slice.cut_apply,dot,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  exact congrArg₂ (· - ·) (dot_mean _ _ _) (dot_mean _ _ _)

def clash (a b : Slice Q) (q : Q) :=
  ∀ u ∈ a.coarse, ∃ t : Q, u*t⁻¹ ∈ a.fine ∧ q⁻¹*t*q ∈ b.fine ∧
    ∀ x ∈ a.fine, t*x*t⁻¹ ∈ a.fine

theorem clash_zero {a b : Slice Q} {q : Q} (h : clash a b q)
    [NeZero (Nat.card Q : K)] (f : Q → K) :
    Slice.cut K a (rot K q (Slice.cut K b f)) = 0 := by
  let g := rot K q (Slice.cut K b f)
  have he : Fixed a.coarse (mean K a.fine g) := by
    intro x u hu
    obtain ⟨t,ht,ht',hh⟩ := h u hu
    let j (z : a.fine) : a.fine := ⟨t*z.val*t⁻¹,hh _ z.property⟩
    have hj : Function.Injective j := by
      intro c d hcd
      exact Subtype.ext (mul_left_cancel (mul_right_cancel (show t*c.val*t⁻¹ = t*d.val*t⁻¹ from
        congrArg Subtype.val hcd)))
    let e := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
    let w : a.fine := ⟨u*t⁻¹,ht⟩
    change _ * (∑ z : a.fine, g (x*u*z.val)) = _ * (∑ z : a.fine, g (x*z.val))
    rw [← Equiv.sum_comp (e.trans (Equiv.mulLeft w)) (fun z : a.fine => g (x*z.val))]
    congr 1
    apply sum_congr rfl
    intro z _
    change Slice.cut K b f (x*u*z.val*q) = Slice.cut K b f (x*(u*t⁻¹*(t*z.val*t⁻¹))*q)
    convert b.fine_fixed f (x*(u*t⁻¹*(t*z.val*t⁻¹))*q) _ ht' using 2
    group
  rw [Slice.cut_apply,← mean_nested a.le,mean_fixed he,sub_self]

theorem clash_reverse {a b : Slice Q} {q : Q} (h : clash a b q)
    [NeZero (Nat.card Q : K)] (f : Q → K) :
    Slice.cut K b (rot K q⁻¹ (Slice.cut K a f)) = 0 := by
  apply dot_zero
  intro g
  rw [dot_cut,dot_rot,inv_inv,dot_cut,clash_zero h]
  simp [dot]

end PadicBetti.Single
