module
public import Proofs.Power.Powering
public import Mathlib.Algebra.Group.Conj

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

lemma same_power (h : proj p i a = proj p i b) :
    proj p (i+1) (a^p) = proj p (i+1) (b^p) := by
  have hc : a*b⁻¹ ∈ D p i := by rw [← ker,map_mul,map_inv,h,mul_inv_cancel]
  have t := ker.mpr (step hc)
  rw [map_pow] at t
  have z := (central hc b).mul_pow p
  rw [← map_mul, inv_mul_cancel_right, t, one_mul, ← map_pow, ← map_pow] at z
  exact z

variable [Fact p.Prime] (hp : Powerful p G) (ha : Approx G p i)
include hp ha

def roots (hp : Powerful p G) (ha : Approx G p i) : Subgroup G where
  carrier := {x | ∃ c ∈ D p i, proj p (i+2) x = proj p (i+2) (c^p)}
  one_mem' := ⟨1,Subgroup.one_mem _,by simp⟩
  mul_mem' := by
    rintro a b ⟨x,hx,h⟩ ⟨y,hy,k⟩
    exact ⟨x*y,Subgroup.mul_mem _ hx hy, by rw [power_mul hp ha x hy,map_mul,h,k,map_mul]⟩
  inv_mem' := by
    rintro a ⟨x,hx,h⟩
    exact ⟨x⁻¹,Subgroup.inv_mem _ hx,by rw [map_inv,h,inv_pow,map_inv]⟩

instance normal_roots : (roots hp ha).Normal where
  conj_mem := by
    rintro a ⟨x,hx,h⟩ b
    exact ⟨x,hx,by rw [map_mul,map_mul,h,← (central (step hx) b).eq,map_inv,mul_inv_cancel_right]⟩

lemma collect (x y : G) (h : delta x y ∈ D p i) :
    proj p (i+2) (delta (x^p) y) = proj p (i+2) (delta x y ^ p) := by
  have aux (a : G) : a*delta a y = y⁻¹*a*y := by
    simp [delta, mul_assoc]
  apply mul_left_cancel (a := proj p (i+2) (x^p))
  rw [← map_mul, aux, ← map_mul, ← power_mul hp ha x h, aux]
  exact congrArg (proj p (i+2)) (show y⁻¹*x^p*y = (y⁻¹*x*y)^p by
    simpa only [inv_inv] using (conj_pow (i:=p) (a:=y⁻¹) (b:=x)).symm)

lemma root_step : D p (i+1) ≤ roots hp ha := by
  rw [D]
  apply Subgroup.normalClosure_le_normal
  rintro z ⟨x,hx,rfl | ⟨y,rfl⟩⟩
  · exact ⟨x,hx,rfl⟩
  cases i with
  | zero =>
    suffices h : Subgroup.closure (Set.range fun z : G => z^(if p = 2 then p*p else p)) ≤ roots hp ha from
      h (hp x y)
    rw [Subgroup.closure_le]
    rintro z ⟨w,rfl⟩
    split
    · exact ⟨w^p,by simp [D],by simp only [pow_mul]⟩
    · exact ⟨w,by simp [D],rfl⟩
  | succ k =>
    obtain ⟨g,hg⟩ := ha x hx
    rw [pow_succ,pow_mul] at hg
    have hc := shift (high g p k) y
    exact ⟨_,hc,(same_delta hg y).trans (collect hp ha _ _ hc)⟩

omit ha in
lemma approx_all (n : ℕ) : Approx G p n := by
  induction n with
  | zero => intro x _; exact ⟨x,by simp⟩
  | succ k ih =>
    intro x hx
    obtain ⟨c,hc,h⟩ := root_step hp ih hx
    obtain ⟨g,hg⟩ := ih c hc
    exact ⟨g,by rw [pow_succ,pow_mul]; exact h.trans (same_power hg)⟩

end NonNormalTower.Power
