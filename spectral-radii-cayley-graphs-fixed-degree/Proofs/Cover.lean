module
public import Proofs.Replace
public import Proofs.OrdinaryInterval
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- Cover a range for every possible fixed background of the remaining degree. -/
def Cover (k : ℕ) (b : ℝ) (l : ℕ) (F : ℝ → ℝ) :=
  ∀ (j : ℕ), j+l = k → ∀ A : ℝ → ℝ, Bundle k b j A → ContinuousOn A (Window k) →
    ∀ x : ℝ, x ≤ 4 * √k →
      (∃ w ∈ Window k, w⁻¹ + A w + l*rho w ≤ x) →
      (∀ w ∈ Window k, x ≤ w⁻¹ + A w + l*rho w + F w) →
      symDegree k (x/k)

variable {j k l : ℕ} {F H g : ℝ → ℝ}

theorem Cover.weaken (h : Cover k b l F) (e : ∀ w ∈ Window k, H w ≤ F w) :
    Cover k b l H := by
  intro i hi A ha hc x hx hlo hhi
  exact h _ hi _ ha hc x hx hlo (fun w hw => (hhi w hw).trans (by linarith [e w hw]))

theorem Cover.extend (h : Cover k b l F) (hd : 100000000 ≤ (k:ℝ)) (hb : 1 ≤ b) (hs : 20*b ≤ √k)
    (hg : Gain k b j g) (e : ∀ w ∈ Window k, g w ≤ F w) :
    Cover k b (j+l) (fun w => g w + F w) := by
  intro i hi A ha hc x hx hlo hhi
  have hh : i+j+l = k := by omega
  have cc : ContinuousOn (fun w => j*rho w) (Window k) :=
    continuousOn_const.mul (rho_cont (by linarith))
  by_cases hu : ∀ w ∈ Window k, x ≤ w⁻¹ + A w + (j+l : ℕ)*rho w + F w
  · apply h _ hh _ (ha.add (free_bundle j hb hd hs)) (hc.add cc) _ hx
    · obtain ⟨w,hw,hl⟩ := hlo
      refine ⟨w,hw,?_⟩
      rw [Nat.cast_add] at hl
      linarith
    · intro w hw
      have hh := hu w hw
      rw [Nat.cast_add] at hh
      linarith
  push Not at hu
  obtain ⟨w,hw,hlt⟩ := hu
  apply h _ hh _ (ha.add hg.1) (hc.add (cc.add hg.2)) _ hx
  · refine ⟨w,hw,?_⟩
    rw [Nat.cast_add] at hlt
    linarith [e w hw]
  · intro y hy
    have hh := hhi y hy
    rw [Nat.cast_add] at hh
    linarith

theorem Cover.many (h : Cover k b l F) (hd : 100000000 ≤ (k:ℝ)) (hb : 1 ≤ b) (hs : 20*b ≤ √k)
    (hg : Gain k b j g) (e : ∀ w ∈ Window k, g w ≤ F w) (hp : ∀ w ∈ Window k, 0 ≤ g w)
    (n : ℕ) : Cover k b (n*j+l) (fun w => n*g w + F w) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have h' := ih.extend hd hb hs hg (by
      intro w hw
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hp _ hw),e w hw])
    rw [Nat.succ_mul,Nat.add_comm (n*j) j,Nat.add_assoc]
    exact h'.weaken (by intro w _; rw [Nat.cast_succ]; exact le_of_eq (by ring))

theorem base_cover (n : ℕ) (hn : 100*log k ≤ (levels n).N)
    (hd : 100000000 ≤ (k:ℝ)) (hb : 6 ≤ b) (hs : 20*b ≤ √k) :
    Cover k b 6 (fun w => w^(2*digits n+3)) := by
  intro i hi A ha hc x hx hlo hhi
  simp only [show ((6:ℕ):ℝ) = 6 by norm_num] at hlo hhi
  exact ordinary_interval n hn hd hb hs hi ha hc hx hlo hhi

/-- Descending through the cycle lengths. The unnormalized width at
the bottom scale is supplied by the six-generator marking. -/
theorem cycles_cover (n M : ℕ) (hn : 100*log k ≤ (levels n).N)
    (hd : 100000000 ≤ (k:ℝ)) (hb : 6 ≤ b) (hs : 20*b ≤ √k)
    (hm : 64*√k ≤ M) (hsz : 20*((2*digits n+5 : ℕ):ℝ) ≤ √k) :
    Cover k b ((2*digits n+3)*(M*2) + 6) (fun w => M*w^2/8) := by
  let L := 2*digits n+3
  have aux (a : ℕ) (ha : a ≤ L) :
      Cover k b (a*(M*2) + 6) (fun w => 2*w^(L-a+1)) := by
    induction a with
    | zero =>
      rw [zero_mul,zero_add]
      apply (base_cover n hn hd hb hs).weaken
      intro w hw
      rw [Nat.sub_zero,pow_succ]
      change _ ≤ w^L
      have := window_small hd hw
      have wp := window_pos (by linarith : 0 < (k:ℝ)) hw
      nlinarith [mul_le_mul_of_nonneg_left (show 2*w ≤ 1 by linarith) (pow_nonneg wp.le L)]
    | succ a ih =>
      have hl : L-a+2 ≤ 2*digits n+5 := by unfold L;omega
      obtain ⟨g,hg,he⟩ := cycle_gain (L-a+2) (by omega) (by linarith : 2 ≤ b) hd
        (by linarith [show ((L-a+2:ℕ):ℝ) ≤ ((2*digits n+5:ℕ):ℝ) by exact_mod_cast hl])
      rw [show L-a+2-1 = L-a+1 by omega] at he
      have hu (w : ℝ) (hw : w ∈ Window k) : g w ≤ 2*w^(L-a+1) := (he w hw).2
      have hp (w : ℝ) (hw : w ∈ Window k) : 0 ≤ g w :=
        le_trans (by have := window_pos (by linarith : 0 < (k:ℝ)) hw;positivity) (he w hw).1
      rw [Nat.succ_mul,Nat.add_comm (a*(M*2)) (M*2),Nat.add_assoc]
      apply ((ih (by omega)).many hd (by linarith) hs hg hu hp M).weaken
      intro w hw
      have wp := window_pos (by linarith : 0 < (k:ℝ)) hw
      have hw' : 16 ≤ M*w := by
        have h1 := (div_le_iff₀ (by positivity : 0 < 4*√k)).mp hw.1
        nlinarith [mul_le_mul_of_nonneg_right hm wp.le]
      rw [show L-(a+1)+1 = L-a by omega]
      have h1 : w^(L-a+1)/8 ≤ g w := (he w hw).1
      rw [pow_succ] at h1 ⊢
      linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) M),
        mul_le_mul_of_nonneg_right hw' (pow_nonneg wp.le (L-a)),mul_nonneg (pow_nonneg wp.le (L-a)) wp.le]
  have lpos : 1 ≤ L := by unfold L;omega
  have tail := aux (L-1) (by omega)
  rw [show L-(L-1)+1 = 2 by omega] at tail
  obtain ⟨g,hg,he⟩ := cycle_gain 3 le_rfl (by linarith : 2 ≤ b) hd
    (by norm_num; have : 10000 ≤ √k := by rw [Real.le_sqrt (by norm_num) (by positivity)];linarith
        linarith)
  have hp (w : ℝ) (hw : w ∈ Window k) : 0 ≤ g w :=
    le_trans (by norm_num; positivity) (he w hw).1
  change Cover k b (L*(M*2)+6) _
  rw [show L*(M*2)+6 = M*2 + ((L-1)*(M*2)+6) by
    rw [← Nat.add_assoc,Nat.add_comm (M*2),← Nat.succ_mul (L-1),Nat.succ_eq_add_one,Nat.sub_add_cancel lpos]]
  apply (tail.many hd (by linarith) hs hg (fun w hw => (he w hw).2) hp M).weaken
  intro w hw
  have h : w^2/8 ≤ g w := (he w hw).1
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M),sq_nonneg w]

end
end SpectralRadii.Walk
