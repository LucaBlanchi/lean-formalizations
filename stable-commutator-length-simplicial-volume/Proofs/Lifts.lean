module
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

abbrev U := CircleDeg1Liftˣ
def act (f : U) (x : ℝ) := f.val x

theorem ext {f g : U} (h : ∀ x, act f x = act g x) : f = g :=
  Units.ext (CircleDeg1Lift.ext h)

@[simp] theorem mul_act (f g : U) (x : ℝ) : act (f*g) x = act f (act g x) := rfl
@[simp] theorem one_act (x : ℝ) : act 1 x = x := rfl
@[simp] theorem inv_act (f : U) (x : ℝ) : act f⁻¹ (act f x) = x :=
  CircleDeg1Lift.units_inv_apply_apply f x
@[simp] theorem act_inv (f : U) (x : ℝ) : act f (act f⁻¹ x) = x :=
  CircleDeg1Lift.units_apply_inv_apply f x
@[simp] theorem act_add (f : U) (x : ℝ) (n : ℤ) : act f (x+n) = act f x + n :=
  f.val.map_add_int x n
@[simp] theorem act_one (f : U) (x : ℝ) : act f (x+1) = act f x + 1 := f.val.map_add_one x
theorem inc (f : U) : StrictMono (act f) := (CircleDeg1Lift.toOrderIso f).strictMono

def tr (x : ℝ) : U := CircleDeg1Lift.translate (Multiplicative.ofAdd x)
@[simp] theorem tr_act (a x : ℝ) : act (tr a) x = a+x := rfl
@[simp] theorem tr_inv (a : ℝ) : (tr a)⁻¹ = tr (-a) :=
  (map_inv CircleDeg1Lift.translate (Multiplicative.ofAdd a)).symm
theorem tr_add (a b : ℝ) : tr (a+b) = tr a * tr b :=
  map_mul CircleDeg1Lift.translate _ _
@[simp] theorem tr_zero : tr 0 = 1 := map_one CircleDeg1Lift.translate

theorem fabricate (f : ℝ → ℝ) (hf : StrictMono f) (hs : Surjective f)
    (ht : ∀ x, f (x+1) = f x + 1) : ∃ g : U, ∀ x, act g x = f x := by
  let g : CircleDeg1Lift := ⟨⟨f,hf.monotone⟩,ht⟩
  have he : IsUnit g := CircleDeg1Lift.isUnit_iff_bijective.mpr ⟨hf.injective,hs⟩
  exact ⟨he.unit,fun _ => rfl⟩

def band (a b : ℝ) := {x : ℝ | ∃ n : ℤ, a + n < x ∧ x < b + n}
def On (s : Set ℝ) (f : U) := ∀ x, x ∉ s → act f x = x
variable {s r : Set ℝ} {a b : ℝ} {f g : U}

theorem band_mono {l u : ℝ} (hl : l ≤ a) (hu : b ≤ u) : band a b ⊆ band l u := by
  rintro x ⟨n,h1,h2⟩
  exact ⟨n,by linarith,by linarith⟩

theorem band_disjoint {c d : ℝ} (h : b ≤ c) (h' : d ≤ a+1) :
    Disjoint (band a b) (band c d) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨m,h1,h2⟩ ⟨n,h3,h4⟩
  by_cases e : m ≤ n
  · linarith [show (m:ℝ) ≤ n by exact_mod_cast e]
  · linarith [show (n:ℝ)+1 ≤ m by exact_mod_cast (show n+1 ≤ m by omega)]

theorem On.mono (h : On s f) (hs : s ⊆ r) : On r f :=
  fun _ hx => h _ (fun e => hx (hs e))

theorem On.inv (h : On s f) : On s f⁻¹ := by
  intro x hx
  simpa only [h x hx] using inv_act f x

theorem On.mul (h : On s f) (k : On s g) : On s (f*g) := by
  intro x hx;rw [mul_act,k x hx,h x hx]

theorem On.inside (h : On s f) {x : ℝ} (hx : x ∈ s) : act f x ∈ s := by
  by_contra hn
  exact hn ((h.inv _ hn).symm ▸ (by simpa using hx : act f⁻¹ (act f x) ∈ s))

theorem On.conj (h : On s f) (g : U) : On (act g '' s) (g*f*g⁻¹) := by
  intro x hx
  have hh : act g⁻¹ x ∉ s := fun he => hx ⟨_,he,act_inv _ _⟩
  rw [mul_act,mul_act,h _ hh,act_inv]

theorem band_image (g : U) (a b : ℝ) : act g '' band a b = band (act g a) (act g b) := by
  ext x
  constructor
  · rintro ⟨y,⟨n,h1,h2⟩,rfl⟩
    exact ⟨n,by simpa using inc g h1,by simpa using inc g h2⟩
  · rintro ⟨n,h1,h2⟩
    exact ⟨act g⁻¹ x,⟨n,by simpa using inc g⁻¹ h1,by simpa using inc g⁻¹ h2⟩,act_inv _ _⟩

theorem On.comm (h : On s f) (k : On r g) (hd : Disjoint s r) : Commute f g := by
  apply ext
  intro x
  rw [mul_act,mul_act]
  by_cases hs : x ∈ s
  · rw [k _ (Set.disjoint_left.mp hd hs),k _ (Set.disjoint_left.mp hd (h.inside hs))]
  by_cases hr : x ∈ r
  · rw [h _ hs,h _ (Set.disjoint_right.mp hd (k.inside hr))]
  · simp [h _ hs,k _ hr]

theorem fixes_band (h : act f a = a) : On (band a (a+1)) f := by
  intro x hn
  let n := ⌊x-a⌋
  have lo : a + n ≤ x := by unfold n;linarith [Int.floor_le (x-a)]
  have hi : x < a+1+n := by unfold n;linarith [Int.lt_floor_add_one (x-a)]
  have he := lo.eq_of_not_lt (fun e => hn ⟨n,e,hi⟩)
  rw [← he,act_add,h]


end DiagonalAmalgam.Rot
end
