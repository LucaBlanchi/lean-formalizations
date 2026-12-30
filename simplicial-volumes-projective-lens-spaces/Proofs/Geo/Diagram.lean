module

public import Proofs.Geo.Height

/-! Pairing the levels into complex coordinates in independent real directions. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

omit [NeZero r] in
lemma height_zero (v : Fin n → ZMod (2*r)) (x : Body n) (p : n < k) : height v x k = 0 := by
  refine sum_eq_zero fun s _ => ?_
  have h : s.card ≤ n := by simpa using card_le_univ s
  rw [ite_eq_right (by omega)]

omit [NeZero r] in
lemma height_value (v : Fin n → ZMod (2*r)) (x : Body n)
    {s : Finset (Fin n)} (e : s.Nonempty) (p : 0 < gap s x) :
    height v x s.card = gap s x • phase (v (s.min' e)) := by
  unfold height
  rw [sum_eq_single s]
  · simp [shade,e]
  · intro t _ h
    by_cases q : t.card = s.card
    · have z : gap t x = 0 := le_antisymm
        (le_of_not_gt (fun z => h (gap_unique x z p q))) (gap_nn _ _)
      simp [z]
    simp [q]
  simp

omit [NeZero r] in
lemma height_form (v : Fin n → ZMod (2*r)) (x : Body n) (k : ℕ) :
    ∃ (a : ZMod (2*r)) (t : ℝ), height v x (k+1) = t • phase a := by
  by_cases h : ∃ s : Finset (Fin n), s.card = k+1 ∧ 0 < gap s x
  · obtain ⟨s,e,p⟩ := h
    rw [←e]
    exact ⟨_,_,height_value v x (card_pos.mp (by omega)) p⟩
  refine ⟨0,0,?_⟩
  rw [zero_smul]
  apply sum_eq_zero
  intro s _
  split
  next e =>
    have z : gap s x = 0 := le_antisymm
      (le_of_not_gt (fun p => h ⟨s,e,p⟩)) (gap_nn _ _)
    rw [z,zero_smul]
  rfl

lemma tilted (a : ZMod (2*r)) : (phase a * ray r (1/2)).im ≠ 0 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have f {t : ℝ} (p : 0 < t) (q : t < r) : 0 < (ray r t).im := by
    rw [ray,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hr).mpr q))
  rw [phase,← ray_add]
  by_cases g : a.val < r
  · have u : (a.val:ℝ)+1 ≤ r := by exact_mod_cast g
    exact (f (by positivity) (by linarith)).ne'
  have u : (r:ℝ) ≤ a.val := by exact_mod_cast le_of_not_gt g
  have e : (a.val:ℝ)+1 ≤ 2*r := by exact_mod_cast ZMod.val_lt a
  let t : ℝ := a.val+1/2-r
  rw [show (a.val:ℝ)+1/2 = t+r by unfold t;ring,ray_add,ray_half,mul_neg_one,Complex.neg_im]
  exact neg_ne_zero.mpr (f (by unfold t;linarith) (by unfold t;linarith)).ne'

lemma two_levels (v : Fin n → ZMod (2*r)) (x : Body n) (j : ℕ)
    (e : height v x (2*j+1) + height v x (2*j+2) * ray r (1/2) = 0) :
    height v x (2*j+1) = 0 ∧ height v x (2*j+2) = 0 := by
  obtain ⟨a,s,g⟩ := height_form v x (2*j)
  obtain ⟨b,t,l⟩ := height_form v x (2*j+1)
  rw [g,l] at e ⊢
  have y := congrArg (fun z => (phase (-a) * z).im) e
  simp only [mul_add,mul_zero,←mul_assoc,mul_smul_comm,smul_mul_assoc,←phase_add,
    neg_add_cancel,phase_zero,Complex.add_im,Complex.smul_im,Complex.one_im,Complex.zero_im,
    smul_eq_mul,mul_zero,zero_add] at y
  have z : t = 0 := (mul_eq_zero.mp y).resolve_right (tilted _)
  rw [z,zero_smul,zero_mul,add_zero] at e
  exact ⟨e,by rw [z,zero_smul]⟩

def diagram (v : Fin n → ZMod (2*r)) (x : Body n) : Pt :=
  fun i => height v x (2*i+1) + height v x (2*i+2) * ray r (1/2)

lemma diagram_ne (v : Fin n → ZMod (2*r)) (x : Body n) : diagram v x ≠ 0 := by
  intro e
  obtain ⟨s,p,q⟩ := some_gap x
  have y : height v x s.card ≠ 0 := by
    rw [height_value v x p q]
    exact smul_ne_zero q.ne' (norm_ne_zero_iff.mp (by rw [phase_norm];exact one_ne_zero))
  have g : 0 < s.card := card_pos.mpr p
  let j := (s.card-1)/2
  obtain h|h : s.card = 2*j+1 ∨ s.card = 2*j+2 := by unfold j;omega
  · exact y (h.symm ▸ (two_levels v x j (congrFun e j)).1)
  exact y (h.symm ▸ (two_levels v x j (congrFun e j)).2)

lemma diagram_fits (h : Allowed N r) (hn : n ≤ N)
    (v : Fin n → ZMod (2*r)) (x : Body n) : Fits N (diagram v x) := by
  constructor
  · intro i p
    rw [diagram,height_zero _ _ (by omega),height_zero _ _ (by omega),zero_mul,zero_add]
  intro i p
  rw [diagram,height_zero _ _ (by omega : n < 2*i+2),zero_mul,add_zero]
  rcases h with ⟨k,hk⟩|h
  · rw [height_zero _ _ (by omega),Complex.zero_im]
  subst r
  obtain ⟨a,t,e⟩ := height_form v x (2*i)
  have l := ZMod.val_lt a
  have z : a.val = 0 ∨ a.val = 1 := by omega
  rw [e,Complex.smul_im,phase]
  rcases z with z|z
  · rw [z,Nat.cast_zero,ray_zero,Complex.one_im,smul_zero]
  rw [z,ray_half,Complex.neg_im,Complex.one_im,neg_zero,smul_zero]

end CyclicBar.Geo
