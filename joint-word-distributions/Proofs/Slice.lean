module
public import Proofs.Classification
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section
noncomputable section
namespace WordTests
open Finset
variable {G : Type} [Group G] {r : ℕ}

def axis (i : Fin r) (g : G) : Fin r → G := Pi.mulSingle i g

@[simp] theorem axis_same (i : Fin r) (g : G) : axis i g i = g :=
  Pi.mulSingle_eq_same _ _

@[simp] theorem axis_other {i j : Fin r} (h : j ≠ i) (g : G) : axis i g j = 1 :=
  Pi.mulSingle_eq_of_ne h _

@[simp] theorem axis_one (i : Fin r) : axis i (1 : G) = 1 :=
  Pi.mulSingle_one _

theorem axis_mul (i : Fin r) (a b : G) : axis i (a*b) = axis i a * axis i b :=
  Pi.mulSingle_mul _ _ _

def stable (f : (Fin r → G) → ℝ) : Set (Fin r → G) := {g | ∀ w, f (g*w) = f w}

theorem stable_all {f : (Fin r → G) → ℝ} (N : Subgroup G)
    (h : ∀ i, ∀ n : N, axis i n.val ∈ stable f) (y : Fin r → N) :
    lift r N.subtype y ∈ stable f := by
  let z (s : Finset (Fin r)) (j : Fin r) := if j ∈ s then (y j).val else 1
  have aux (s : Finset (Fin r)) : z s ∈ stable f := by
    induction s using Finset.induction_on with
    | empty => intro w; simp [show z ∅ = 1 from funext (by simp [z])]
    | @insert i s hi ih =>
      have e : z (insert i s) = axis i (y i).val * z s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z,hi]
        · simp [z,hj]
      intro w
      rw [e,mul_assoc,h i (y i) _,ih w]
  simpa only [show z univ = lift r N.subtype y from funext (by simp [z,lift])] using aux univ

variable [Finite G]

def smooth (f : (Fin r → G) → ℝ) (i : Fin r) (N : Normal G) (w : Fin r → G) :=
  avg fun n : N.val => f (axis i n.val * w)

theorem smooth_stable (f : (Fin r → G) → ℝ) (i : Fin r) (N : Normal G) :
    stable f ⊆ stable (smooth f i N) := by
  intro g hg w
  apply avg_equiv (MulAut.conjNormal (H := N.val) (g i)).symm.toEquiv
  intro n
  have e : axis i n.val * g =
      g * axis i ((MulAut.conjNormal (H := N.val) (g i)).symm n).val := by
    funext j
    by_cases hj : j = i
    · subst j; simp [MulAut.conjNormal_symm_apply,← mul_assoc]
    · simp [hj]
  rw [← mul_assoc,e,mul_assoc,hg _]
  rfl

theorem smooth_single (f : (Fin r → G) → ℝ) (i : Fin r) (N : Normal G) (a : N.val) :
    axis i a.val ∈ stable (smooth f i N) := by
  intro w
  simpa only [smooth,Subgroup.coe_mul,axis_mul,mul_assoc] using
    right (fun n : N.val => f (axis i n.val * w)) a

theorem smooth_cancel {f : (Fin r → G) → ℝ} (hf : Cancels f) (i : Fin r) (N : Normal G) :
    Cancels (smooth f i N) := by
  intro M hm h x
  unfold smooth
  rw [avg_comm]
  simp only [← mul_assoc,hf M hm h,avg_const]

def Seen (i : Fin r) (f : (Fin r → G) → ℝ) (N : Normal G) :=
  ¬∀ n : N.val, axis i n.val ∈ stable f

theorem slices (hv : Visible r G) :
    ∃ (T : Fin r → Normal G → Prop) (b : Fin r → G → ℝ),
      (∀ i, b i 1 ≠ 0) ∧ (∀ i N, T i N → ∀ y, avg (fun n : N.val => b i (n.val*y)) = 0) ∧
      ∀ N, N ≠ ⊥ → ∃ i, T i N := by
  classical
  let S : Set (Set (Fin r → G)) := {A | ∃ f, f ≠ 0 ∧ Cancels f ∧ stable f = A}
  obtain ⟨f₀,h₀,c₀⟩ := hv
  obtain ⟨_,⟨f,hf,cf,rfl⟩,maximal⟩ := (Set.toFinite S).exists_maximal
    ⟨_,f₀,fun he => h₀ (congrFun he _),c₀,rfl⟩
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  refine ⟨fun i => Seen i f,fun i y => f (axis i y * w),?_,?_,?_⟩
  · intro i; simpa using hw
  · intro i N h y
    have e : smooth f i N = 0 := by
      by_contra hn
      have le := maximal (show stable (smooth f i N) ∈ S from
        ⟨_,hn,smooth_cancel cf i N,rfl⟩) (smooth_stable f i N)
      exact h (fun n => le (smooth_single f i N n))
    simpa only [smooth,axis_mul,mul_assoc,Pi.zero_apply] using congrFun e (axis i y * w)
  · intro N hn
    by_contra! h
    have all : ∀ i, ∀ n : N.val, axis i n.val ∈ stable f := fun i => not_not.mp (h i)
    have hne : N.val ≠ ⊥ := fun he => hn (Subtype.ext he)
    have cw (y : Fin r → N.val) : f (w * lift r N.val.subtype y) = f w := by
      let z : Fin r → N.val := fun i => MulAut.conjNormal (w i) (y i)
      have ez : w * lift r N.val.subtype y = lift r N.val.subtype z * w := by
        funext i
        simp [lift,z,MulAut.conjNormal_apply,mul_assoc]
      rw [ez,stable_all N.val all z w]
    exact hw (by simpa only [Pi.zero_apply,cw,avg_const] using cf N.val N.property hne w)

end WordTests
