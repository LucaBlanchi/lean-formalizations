module

public import Proofs.Geo.Phase

/-! Scalar actions on the sphere and their two periodic chain operators. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]

def Allowed (N r : ℕ) := Even N ∨ r = 1

variable (h : Allowed N r)

lemma fits_phase (a : ZMod (2*r)) (x : Sphere N) (t : Allowed N r) :
    Fits N (phase a • x.val) := by
  constructor
  · intro j q;simp [x.property.1.1 _ q]
  intro j q
  rcases t with ⟨k,hk⟩|t
  · simp [x.property.1.1 j (by omega)]
  subst r
  have g : a = 0 ∨ a = (1:ℕ) := by
    have l := ZMod.val_lt a
    have e : a.val = 0 ∨ a.val = 1 := by omega
    rcases e with e|e <;> [left;right] <;> simpa using congrArg (fun n : ℕ => (n : ZMod (2*1))) e
  rcases g with rfl|rfl <;> simp only [phase_zero,phase_half,Pi.smul_apply,smul_eq_mul]
  · simp [x.property.1.2 j q]
  simp [x.property.1.2 j q]

def turn (h : Allowed N r) (a : ZMod (2*r)) : C(Sphere N,Sphere N) where
  toFun x := ⟨phase a • x.val,fits_phase a x h,by simpa [square,norm_mul] using x.property.2⟩
  continuous_toFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
    change Continuous (fun x : Sphere N => phase a • x.val)
    apply continuous_pi
    intro i
    change Continuous (fun x : Sphere N => phase a * x.val i)
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

lemma turn_val (a : ZMod (2*r)) (x : Sphere N) (i : ℕ) :
    (turn h a x).val i = phase a * x.val i := rfl

lemma turn_zero : turn h 0 = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (show phase (0 : ZMod (2*r)) • x.val = x.val by simp)

lemma turn_add (a b : ZMod (2*r)) : turn h (a+b) = (turn h a).comp (turn h b) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (show phase (a+b) • x.val = phase a • phase b • x.val by rw [phase_add,mul_smul])

lemma turn_free (a : ZMod (2*r)) (x : Sphere N) (e : turn h a x = x) : a = 0 := by
  obtain ⟨i,_,v⟩ := exists_coord x
  by_contra q
  apply phase_ne q
  apply mul_right_cancel₀ v
  rw [←turn_val h,e,one_mul]

lemma turn_first (a : ZMod (2*r)) : Set.MapsTo (turn h a) (First N j) (First N j) := by
  intro x hx i q
  rw [turn_val,hx i q,mul_zero]

def shift (h : Allowed N r) (a : ZMod (2*r)) :
    Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m := push (turn h a)

def total (h : Allowed N r) : Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m :=
  ∑ a : ZMod (2*r), shift h a

def diff (h : Allowed N r) : Sc A (Sphere N) m →ₗ[A] Sc A (Sphere N) m :=
  shift h 1 - LinearMap.id

lemma diff_eq (c : Sc A (Sphere N) m) : diff h c = shift h 1 c - c := rfl

lemma total_eq (c : Sc A (Sphere N) m) : total h c = ∑ a, shift h a c := by
  rw [total,LinearMap.sum_apply]

@[simp] lemma shift_zero (c : Sc A (Sphere N) m) : shift h 0 c = c := by
  rw [shift,turn_zero,push_id]

lemma shift_add (a b : ZMod (2*r)) (c : Sc A (Sphere N) m) :
    shift h (a+b) c = shift h a (shift h b c) := by rw [shift,turn_add,push_comp];rfl

lemma shift_total (a : ZMod (2*r)) (c : Sc A (Sphere N) m) :
    shift h a (total h c) = total h c := by
  rw [total_eq,map_sum]
  simp only [←shift_add]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (by intro i;rfl)

lemma total_shift (a : ZMod (2*r)) (c : Sc A (Sphere N) m) :
    total h (shift h a c) = total h c := by
  rw [total_eq,total_eq]
  simp only [←shift_add]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (by intro i;rfl)

lemma diff_total (c : Sc A (Sphere N) m) : diff h (total h c) = 0 := by
  rw [diff_eq,shift_total,sub_self]

lemma total_diff (c : Sc A (Sphere N) m) : total h (diff h c) = 0 := by
  rw [diff_eq,map_sub,total_shift,sub_self]

lemma bd_shift (a : ZMod (2*r)) (c : Sc A (Sphere N) (m+1)) :
    bd (shift h a c) = shift h a (bd c) := bd_push _ _

lemma bd_total (c : Sc A (Sphere N) (m+1)) : bd (total h c) = total h (bd c) := by
  simp only [total_eq,map_sum,bd_shift]

lemma bd_diff (c : Sc A (Sphere N) (m+1)) : bd (diff h c) = diff h (bd c) := by
  simp only [diff_eq,map_sub,bd_shift]

end CyclicBar.Geo
