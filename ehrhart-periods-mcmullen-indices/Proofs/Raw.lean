module

public import Proofs.Choose
public import Proofs.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EhrhartCaps
namespace Cross
open Set
variable {ι : Type} [Fintype ι] {a j D : ℕ} {c : Cone}
abbrev Space (j : ℕ) (ι : Type) := Option (Fin j ⊕ ι) → ℝ
def depth (a : ℕ) (x : Space j ι) := 1 - ((a:ℝ)+1)*x none
def outX (x : Space j ι) : Fin j → ℝ := fun i => x (some (.inl i))
def outY (x : Space j ι) : ι → ℝ := fun i => x (some (.inr i))

omit [Fintype ι] in
theorem depth_affine (a : ℕ) (x y : Space j ι) (u v : ℝ) (e : u+v=1) :
    depth a (u • x + v • y) = u*depth a x + v*depth a y := by
  simp only [depth,Pi.add_apply,Pi.smul_apply,smul_eq_mul];linarith

variable (S : Cross a c ι)
def raw (j : ℕ) : Cut (Option (Fin j ⊕ ι)) where
  region := {x | outX x ∈ box _ (-(depth a x)) (1 + depth a x) ∧ outY x ∈ S.sect (depth a x)}
  height x := depth a x - (a:ℝ)^2
  affine := by
    intro x y u v e
    rw [depth_affine _ _ _ _ _ e];linear_combination (a:ℝ)^2 * e
  convex := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ u v hu hv he
    rw [Set.mem_ofPred_eq,depth_affine _ _ _ _ _ he]
    refine ⟨fun i => ?_, S.add (S.scale hu hx') (S.scale hv hy')⟩
    change -_ ≤ u*outX x i + v*outX y i ∧ u*outX x i + v*outX y i ≤ _
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hx i).1 hu,mul_le_mul_of_nonneg_left (hy i).1 hv]
    · linarith [mul_le_mul_of_nonneg_left (hx i).2 hu,mul_le_mul_of_nonneg_left (hy i).2 hv]

def layer (j : ℕ) (h : ℝ) := {x ∈ (S.raw j).region | depth a x = h}

theorem layer_eq (j : ℕ) (h : ℝ) :
    S.layer j h = push ((1-h)/(a+1)) '' join (box (Fin j) (-h) (1+h)) (S.sect h) := by
  have hp : (a:ℝ)+1 ≠ 0 := by positivity
  ext x
  constructor
  · rintro ⟨⟨hx,hy⟩,e⟩
    rw [e] at hx hy
    refine ⟨x ∘ some,⟨hx,hy⟩,?_⟩
    ext i
    cases i with
    | none => rw [push_none,div_eq_iff hp];unfold depth at e;linarith
    | some i => rfl
  · rintro ⟨y,⟨hx,hy⟩,rfl⟩
    have e : depth a (push ((1-h)/(a+1)) y) = h := by
      rw [depth,push_none,mul_div_cancel₀ _ hp];ring
    exact ⟨⟨by rw [e];exact hx,by rw [e];exact hy⟩,e⟩

theorem layer_zero (j : ℕ) (hd : a+1 ∣ D) : Polytope (S.layer j 0) D := by
  rw [layer_eq,S.zero]
  refine push_poly _ ?_ (Polytope.integral (Polytope.join ?_ (Polytope.single _ ?_)) D)
  · obtain ⟨k,hk⟩ := hd
    refine ⟨k,?_⟩
    rw [hk,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Int.cast_natCast,sub_zero]
    field_simp
  · simpa using box_poly (ι:=Fin j) 0 1 (by decide)
  · simpa using (Grid.zero (ι:=ι))

theorem base_eq (j : ℕ) : (S.raw j).base = S.layer j (a^2) := by
  ext x; simp [Cut.base,layer,raw,sub_eq_zero]

theorem base_poly (j : ℕ) : Polytope (S.raw j).base 1 := by
  rw [base_eq,layer_eq]
  refine push_poly _ ⟨1-(a:ℤ),?_⟩ (.join ?_ S.poly)
  · push_cast
    field_simp
    ring
  · have hh := box_poly (ι:=Fin j) (-(a:ℤ)^2) (1+(a:ℤ)^2) (by nlinarith [sq_nonneg (a:ℤ)])
    rw [Int.cast_neg,Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_one] at hh
    exact hh

theorem cap_eq (ha : 0 < a) (j : ℕ) :
    (S.raw j).cap = convexHull ℝ (S.layer j 0 ∪ (S.raw j).base) := by
  have hp : 0 < (a:ℝ)^2 := by positivity
  have hq : 0 < (a:ℝ)+1 := by positivity
  have b : S.layer j 0 ⊆ (S.raw j).cap :=
    fun x hx => ⟨hx.1,sub_nonpos.mpr (hx.2.le.trans hp.le)⟩
  refine Subset.antisymm ?_ (convexHull_min (union_subset b (S.raw j).base_subset) (S.raw j).conv)
  intro x hx
  let h := depth a x
  have hh : 0 ≤ h := S.nn hx.1.2
  have he : h ≤ (a:ℝ)^2 := sub_nonpos.mp hx.2
  rcases hh.eq_or_lt with h0|h1
  · exact subset_convexHull _ _ (.inl ⟨hx.1,h0.symm⟩)
  let N := (a:ℝ)^2
  let t := h/N
  have ht : 0 < t := div_pos h1 hp
  have ht' : t ≤ 1 := (div_le_one hp).mpr he
  let u := fun i => (outX x i + h)/(1+2*h)
  let v := fun i => (1+2*N)*u i - N
  have hu : u ∈ box (Fin j) (-0) (1+0) := by
    intro i
    have hb : -h ≤ outX x i ∧ outX x i ≤ 1+h := hx.1.1 i
    have ht0 : 0 < 1+2*h := by linarith
    simp only [u,neg_zero,add_zero]
    exact ⟨div_nonneg (by linarith) ht0.le,(div_le_one ht0).2 (by linarith)⟩
  have hv : v ∈ box (Fin j) (-N) (1+N) := by
    intro i
    have h' := hu i
    simp only [neg_zero,add_zero] at h'
    have hN : 0 < N := hp
    unfold v
    constructor <;> nlinarith [h'.1,h'.2]
  let A := push ((1-(0:ℝ))/(a+1)) (glue (u,(0:ι→ℝ)))
  let B := push ((1-N)/(a+1)) (glue (v,(N/h) • outY x))
  have ay : A ∈ S.layer j 0 := by
    rw [layer_eq]
    exact ⟨glue (u,(0:ι→ℝ)),⟨hu,show (0:ι→ℝ) ∈ S.sect 0 by rw [S.zero];exact rfl⟩,rfl⟩
  have by' : B ∈ (S.raw j).base := by
    rw [base_eq,layer_eq]
    refine ⟨glue (v,(N/h) • outY x),⟨hv,?_⟩,rfl⟩
    have hm := S.scale (div_pos hp h1).le hx.1.2
    rw [show (a:ℝ)^2 / h * depth a x = N by exact div_mul_cancel₀ _ h1.ne'] at hm
    exact hm
  have eq : (1-t) • A + t • B = x := by
    have hN : 0 < N := hp
    have h2 : 0 < 1+2*h := by linarith
    ext i
    match i with
    | none =>
      simp only [A,B,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,push_none]
      have e : (1-h) = ((a:ℝ)+1)*x none := by unfold h depth;ring
      calc
        _ = (1-h)/(a+1) := by field_simp;ring
        _ = x none := by rw [e,mul_div_cancel_left₀ _ hq.ne']
    | some (.inl i) =>
      simp only [A,B,t,v,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,push_some,glue_inl,outX]
      field_simp
      ring
    | some (.inr i) =>
      simp only [A,B,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,push_some,glue_inr,outY,Pi.zero_apply]
      field_simp
      ring
  rw [←eq]
  exact convex_convexHull ℝ _ (subset_convexHull _ _ (.inl ay)) (subset_convexHull _ _ (.inr by'))
    (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _)

theorem cap_poly (ha : 0 < a) (j : ℕ) (hd : a+1 ∣ D) : Polytope (S.raw j).cap D := by
  rw [S.cap_eq ha]
  exact (S.layer_zero _ hd).hull_union ((S.base_poly _).integral D)

end Cross
end EhrhartCaps
