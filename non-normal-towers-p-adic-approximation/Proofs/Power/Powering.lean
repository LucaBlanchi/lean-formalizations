module
public import Proofs.Power.Series

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

lemma lower (h : proj p i a = proj p i b) (hi : j ≤ i) :
    proj p j a = proj p j b := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul,ker] at h ⊢
  exact down _ hi h

lemma map_delta {H : Type} [Group H] (f : G →* H) (x y : G) :
    f (delta x y) = delta (f x) (f y) := by simp [delta]

lemma proj_central (hx : x ∈ D p i) (z : quot G p (i+1)) :
    Commute (proj p (i+1) x) z := by
  obtain ⟨y,rfl⟩ : ∃ y, proj p (i+1) y = z := QuotientGroup.mk'_surjective _ z
  exact central hx y

lemma raise_left (h : delta x y ∈ D p i) : delta (x^p) y ∈ D p (i+1) := by
  have hc := proj_central h
  have hk := ker.mpr (step h)
  rw [map_pow, map_delta] at hk
  rw [map_delta] at hc
  rw [← ker, map_delta, map_pow, delta, inv_mul_eq_one, slide hc p,hk,mul_one]

lemma raise_pow (h : delta x y ∈ D p i) (n : ℕ) :
    delta (x^(p^n)) y ∈ D p (i+n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ,pow_mul]; exact raise_left ih

def Approx (G : Type) [Group G] (p i : ℕ) : Prop :=
  ∀ x : G, x ∈ D p i → ∃ g : G, proj p (i+1) x = proj p (i+1) (g^(p^i))

def Powerful (p : ℕ) (G : Type) [Group G] : Prop :=
  ∀ x y : G, delta x y ∈ Subgroup.closure (Set.range fun z : G => z^(if p = 2 then p*p else p))

lemma same_delta (h : proj p i a = proj p i b) (y : G) :
    proj p (i+1) (delta a y) = proj p (i+1) (delta b y) := by
  have hc : a*b⁻¹ ∈ D p i := by rw [← ker,map_mul,map_inv,h,mul_inv_cancel]
  have t := (central hc y).eq
  simp only [map_mul,map_inv,mul_assoc] at t
  rw [map_delta,map_delta,delta,delta]
  simp only [mul_inv_rev, mul_assoc]
  have u := congrArg (fun z => (proj p (i+1) a)⁻¹*z*proj p (i+1) b) t
  simp only [mul_assoc,inv_mul_cancel_left, inv_mul_cancel, mul_one] at u
  have v := congrArg Inv.inv u
  simp only [mul_inv_rev,inv_inv,mul_assoc] at v
  simpa only [mul_assoc] using congrArg (· * proj p (i+1) y) v.symm

lemma stronger (hp : Powerful p G) (ha : Approx G p i) (hx : x ∈ D p i)
    (y : G) (h2 : p = 2) : delta x y ∈ D p (i+2) := by
  obtain ⟨g,hg⟩ := ha x hx
  have h0 : delta g y ∈ D p 2 := by
    suffices h : Subgroup.closure (Set.range fun z : G => z^(if p = 2 then p*p else p)) ≤ D p 2 from h (hp g y)
    rw [Subgroup.closure_le]
    rintro z ⟨w,rfl⟩
    simpa [h2,pow_two] using high w p 2
  rw [← ker, same_delta hg,ker]
  have h := raise_pow h0 i
  rwa [show 2+i=i+1+1 by omega] at h

lemma power_mul [hp' : Fact p.Prime] (hp : Powerful p G) (ha : Approx G p i)
    (x : G) (hy : y ∈ D p i) :
    proj p (i+2) ((x*y)^p) = proj p (i+2) (x^p*y^p) := by
  have hc := proj_central (shift hy x)
  rw [map_delta] at hc
  rw [map_pow,map_mul,map_mul,map_pow,map_pow,expand hc,← map_delta]
  suffices proj p (i+2) (delta y x) ^ p.choose 2 = 1 by rw [this,mul_one]
  by_cases h : p = 2
  · rw [ker.mpr (stronger hp ha hy x h),one_pow]
  have hh := hp'.out.two_le
  obtain ⟨n,hn⟩ := hp'.out.dvd_choose_self (k := 2) (by decide) (by omega)
  rw [hn,pow_mul,← map_pow,ker.mpr (step (shift hy x)),one_pow]

end NonNormalTower.Power
