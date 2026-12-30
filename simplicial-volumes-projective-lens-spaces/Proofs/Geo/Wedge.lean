module

public import Proofs.Geo.Apex

/-! Angular sectors of one step and the two open semicircle charts. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def Wedge (r : ℕ) (u : ℂ) := ∀ i : ℕ, i < r → 0 ≤ (ray r i * u).im

omit [NeZero r] in
lemma Wedge.add {v : ℂ} (hu : Wedge r u) (hv : Wedge r v) : Wedge r (u+v) := by
  intro i hi
  rw [mul_add,Complex.add_im]
  exact add_nonneg (hu i hi) (hv i hi)

omit [NeZero r] in
lemma Wedge.smul (hu : Wedge r u) {t : ℝ} (ht : 0 ≤ t) : Wedge r (t • u) := by
  intro i hi
  rw [mul_smul_comm,Complex.smul_im]
  exact mul_nonneg ht (hu i hi)

lemma wedge_ray {s : ℝ} (p : 0 ≤ s) (q : s ≤ 1) : Wedge r (ray r s) := by
  intro i hi
  rw [←ray_add,ray,Complex.exp_ofReal_mul_I_im]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  have he : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  exact mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hr).mpr (by linarith))

lemma ray_mid : 0 < (ray r (1/2)).im := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  rw [ray,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by linarith)).mpr (by linarith)))

def Fan (N j r : ℕ) : Set (Sphere N) := {x | x ∈ First N (j+1) ∧ Wedge r (x.val j)}

omit [NeZero r] in
lemma first_fan : First N j ⊆ Fan N j r := by
  intro x hx
  exact ⟨fun i p => hx i (by omega),fun i hi => by rw [hx _ le_rfl,mul_zero];simp⟩

lemma meridian_fan (h : Allowed N r) : Set.MapsTo (turn h 1) (Meridian N j) (Fan N j r) := by
  rintro x ⟨g,t,p,e⟩
  refine ⟨turn_first h _ g,?_⟩
  rw [turn_val,e,mul_comm,← Complex.real_smul]
  apply Wedge.smul _ p
  have z : phase (1 : ZMod (2*r)) = ray r 1 := by simpa using phase_nat (r:=r) 1
  rw [z]
  exact wedge_ray zero_le_one le_rfl

lemma fan_north (h : Allowed N r) {i : ℕ} (p : i < r) :
    Set.MapsTo (turn h (i : ZMod (2*r))) (Fan N j r) (chamber (middle j) (imagAt j)) := by
  rintro x ⟨a,b⟩
  let y := turn h (i : ZMod (2*r)) x
  have hn : 0 ≤ (y.val j).im := by
    unfold y;rw [turn_val,phase_nat]
    exact b _ p
  rcases hn.eq_or_lt with q|q
  · left
    obtain ⟨l,g,e⟩ := first_live (turn_first h (i : ZMod (2*r)) a)
    by_cases v : l=j
    · subst l;exact Or.inr fun z => e (Complex.ext z q.symm)
    exact Or.inl ⟨l,by omega,e⟩
  exact Or.inr q

lemma half_flip (h : Allowed N r) :
    Set.MapsTo (turn h (r : ZMod (2*r))) (chamber (middle j) (imagAt j))
      (chamber (middle j) (-imagAt j)) := by
  rintro x ((⟨i,p,e⟩|q)|v)
  · exact Or.inl (Or.inl ⟨i,p,by rw [half_turn];exact neg_ne_zero.mpr e⟩)
  · exact Or.inl (Or.inr (by rw [half_turn,Complex.neg_re];exact neg_ne_zero.mpr q))
  right
  change 0 < -((turn h (r : ZMod (2*r)) x).val j).im
  rw [half_turn,Complex.neg_im,neg_neg]
  exact v

end CyclicBar.Geo
