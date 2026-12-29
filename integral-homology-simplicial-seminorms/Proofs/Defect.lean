module

public import Proofs.Ultralimit
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ZeroSeminorm.Digits

variable {G : Type} [Group G]

def deviation (f : G → ℝ) (D : ℝ) : Prop :=
  ∀ x y, |f (x*y) - f x - f y| ≤ D

def homogeneous (f : G → ℝ) : Prop :=
  ∀ x (k : ℕ), f (x^k) = k * f x

def extendsDefect {E : Type} [Group E] (j : E →* G) : Prop :=
  ∀ D f, deviation f D → homogeneous f →
    ∃ g, deviation g D ∧ homogeneous g ∧ ∀ x, g (j x) = f x

def testValues {m : ℕ} (a : Fin m → ℝ) (x : Fin m → G) : Set ℝ :=
  {t | ∃ f, deviation f 1 ∧ homogeneous f ∧ t = (∑ i, a i * f (x i)) / 2}

def isometric {E : Type} [Group E] (j : E →* G) : Prop :=
  ∀ m (a : Fin m → ℝ) (x : Fin m → E), testValues a (j ∘ x) = testValues a x

theorem extendsDefect.isometry {E : Type} [Group E] {j : E →* G} (h : extendsDefect j) :
    isometric j := by
  intro m a x
  ext t
  constructor
  · rintro ⟨f,b,hf,rfl⟩
    refine ⟨f ∘ j,?_,?_,rfl⟩
    · intro u v
      simp only [Function.comp_apply,map_mul]
      exact b (j u) (j v)
    · intro u k
      simp only [Function.comp_apply,map_pow]
      exact hf (j u) k
  · rintro ⟨f,b,hf,rfl⟩
    obtain ⟨g,b',hg,hg'⟩ := h 1 f b hf
    exact ⟨g,b',hg,by simp [hg']⟩

variable {f : G → ℝ} {D : ℝ}

theorem deviation.nonneg (h : deviation f D) : 0 ≤ D :=
  (abs_nonneg _).trans (h 1 1)

theorem homogeneous.unit (h : homogeneous f) : f 1 = 0 := by
  simpa using h 1 0

theorem small_of_linear (x A : ℝ) (h : ∀ n : ℕ, |(n:ℝ)*x| ≤ A) : x = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨n,hg⟩ := exists_nat_gt (A/|x|)
  have hh := h n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hh
  exact not_lt_of_ge hh ((div_lt_iff₀ hp).mp hg)

theorem homogeneous.inv (h : homogeneous f) (b : deviation f D) (x : G) : f x⁻¹ = - f x := by
  apply eq_neg_iff_add_eq_zero.mpr
  apply small_of_linear _ D
  intro n
  have e := b (x⁻¹ ^n) (x^n)
  rw [show (x⁻¹)^n * x^n = 1 by group,h.unit,h,h] at e
  rw [← abs_neg]
  convert e using 2
  ring

theorem homogeneous.conj (h : homogeneous f) (b : deviation f D) (x y : G) :
    f (x*y*x⁻¹) = f y := by
  apply sub_eq_zero.mp
  apply small_of_linear _ (2*D)
  intro n
  have e := b (x*y^n) x⁻¹
  rw [← conj_pow,h,h.inv b] at e
  have a := b x (y^n)
  rw [h] at a
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,
    (abs_le.mp a).1,(abs_le.mp a).2])

/-- The Euclidean algorithm moves one generator into the kernel without
changing the absolute value on the commutator. -/
theorem comm_reduction (χ : G →* Multiplicative ℤ) (h : homogeneous f) (b : deviation f D)
    {A : ℝ} (small : ∀ x y : G, χ y = 1 → |f (x*y*x⁻¹*y⁻¹)| ≤ A)
    (x y : G) : |f (x*y*x⁻¹*y⁻¹)| ≤ A := by
  by_cases hy : χ y = 1
  · exact small x y hy
  let k := - ((χ x).toAdd / (χ y).toAdd)
  have he : y * (x * y^k) * y⁻¹ * (x * y^k)⁻¹ = (x*y*x⁻¹*y⁻¹)⁻¹ := by group
  have hk : k = - ((χ x).toAdd / (χ y).toAdd) := rfl
  have hr := comm_reduction χ h b small y (x*y^k)
  rwa [he,h.inv b,abs_neg] at hr
termination_by (χ y).toAdd.natAbs
decreasing_by
  have hn : (χ y).toAdd ≠ 0 := fun e => hy (Multiplicative.toAdd.injective e)
  rw [map_mul,map_zpow,toAdd_mul,toAdd_zpow,zsmul_eq_mul,Int.cast_id]
  have he : (χ x).toAdd + k * (χ y).toAdd = (χ x).toAdd % (χ y).toAdd := by
    rw [hk]
    linarith [Int.emod_add_mul_ediv (χ x).toAdd (χ y).toAdd]
  rw [he]
  have hb := Int.emod_lt_abs (χ x).toAdd hn
  rw [← Int.natCast_natAbs] at hb
  have := Int.emod_nonneg (χ x).toAdd hn
  omega

/-- For homogeneous quasimorphisms a uniform bound on commutators bounds
the defect. The cubic identity realizes a three-sheeted cover of a pair of pants. -/
theorem of_commutators (h : homogeneous f) (b : deviation f D) {A : ℝ}
    (c : ∀ x y, |f (x*y*x⁻¹*y⁻¹)| ≤ A) : deviation f A := by
  let S := Set.range fun z : G × G => |f (z.1*z.2)-f z.1-f z.2|
  let d := sSup S
  have hd : deviation f d :=
    fun x y => le_csSup (show BddAbove S from ⟨D,fun _ ⟨u,hu⟩ => hu ▸ b u.1 u.2⟩)
      (show _ ∈ S from ⟨(x,y),rfl⟩)
  have improve : d ≤ (2*d+A)/3 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change |f (x*y)-f x-f y| ≤ _
    let u := x*y⁻¹
    let v := x^2*y
    let w := x*y*x⁻¹
    have e : x^3*y^3*((x*y)^3)⁻¹ = w*(u*v*u⁻¹*v⁻¹)*w⁻¹ := by
      unfold u v w
      simp only [pow_succ,pow_zero]
      group
    have hc := hd (x^3*y^3) (((x*y)^3)⁻¹)
    rw [e,h.conj b,h.inv b,h (x*y)] at hc
    have ha := hd (x^3) (y^3)
    rw [h x,h y] at ha
    norm_num at hc ha
    have cc := c u v
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2,
      (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp cc).1,(abs_le.mp cc).2])
  exact fun x y => (hd x y).trans (show d ≤ A by linarith)

theorem cyclic_extension (χ : G →* Multiplicative ℤ) (h : homogeneous f) (b : deviation f D)
    {A : ℝ} (small : ∀ x y, χ x = 1 → χ y = 1 → |f (x*y)-f x-f y| ≤ A) :
    deviation f A := by
  apply of_commutators h b
  apply comm_reduction χ h b
  intro x y hy
  have hc := small (x*y*x⁻¹) y⁻¹ (by simp [hy]) (by simp [hy])
  rwa [h.conj b,h.inv b,sub_neg_eq_add,sub_add_cancel] at hc

end ZeroSeminorm.Digits
