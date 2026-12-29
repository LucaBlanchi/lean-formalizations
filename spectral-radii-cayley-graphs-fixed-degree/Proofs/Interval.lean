module
public import Proofs.Green
@[expose] public section
open Real Set
namespace SpectralRadii

/-- Prefix cylinders split by the next free commutation. -/
def firstChild (i : ℕ) (u : Bits) : Bits := cut (i+1) (Function.update u i true) false
def secondChild (i : ℕ) (u : Bits) : Bits := cut (i+1) (Function.update u i false) true

abbrev Window (d : ℝ) := Icc (1/(4*√d)) (10/√d)
abbrev Domain (d : ℝ) := Icc (1/(8*√d)) (10/√d)

/-- Return series estimates with n the current length and q the marker
parameter at length n+1. The tail child includes every word of that next level. -/
def Gains (a : Bits → ℕ → ℝ) (d K : ℝ) : Prop :=
  ∀ i u, ∃ n q : ℕ, 100 * log d ≤ n ∧ 8*q ≤ n+1 ∧
    ∀ t ∈ Icc (1/(8 * √d)) (1/1000),
      green a (firstChild i u) t - green a (cut i u false) t ≤
        K * t^(4*n+4) * (11/10:ℝ)^(4*n) ∧
      (2:ℝ)^((n+1)-2*q) * t^(4*(n+1)+4) ≤
        green a (secondChild i u) t - green a (cut i u false) t

theorem overlap {a : Bits → ℕ → ℝ} {d K : ℝ}
    (hd : 0 < d) (hk : 0 ≤ K) (hlarge : K * 4096 < d)
    (gain : Gains a d K) (i : ℕ) (u : Bits)
    {t : ℝ} (ht : t ∈ Icc (1/(8*√d)) (1/1000)) :
    green a (firstChild i u) t < green a (secondChild i u) t := by
  obtain ⟨n,q,hn,hq,H⟩ := gain i u
  have hm : (8/5:ℝ)^n ≤ (2:ℝ)^((n+1)-2*q) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8/5) (Nat.le_succ n)).trans (level_size _ q hq)
  exact (sub_lt_sub_iff_right _).mp (((H t ht).1.trans_lt
    (next_gain hd hk hlarge ht.1 hn hm)).trans_le (H t ht).2)

/-- m is the minimum over the inverse window of the background R-transform
plus a positive multiplicity of the variable reciprocal inverse. -/
def Minimum (a : Bits → ℕ → ℝ) (d c : ℝ) (B : ℝ → ℝ) (m : Bits → ℝ) : Prop :=
  ∀ x, IsLeast {y | ∃ w ∈ Window d, ∃ t ∈ Domain d,
    t * green a x t = w ∧ y = B w + c/t} (m x)

theorem interval_of_gains {a : Bits → ℕ → ℝ} {d K c : ℝ} {B : ℝ → ℝ} {m : Bits → ℝ}
    (hd : 0 < d) (hk : 0 ≤ K) (hlarge : K * 4096 < d)
    (hu : 10 / √d ≤ 1/1000)
    (coeff : Walks a) (gain : Gains a d K) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) (hmin : Minimum a d c B m) :
    range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) := by
  have hl : 0 < 1 / (8 * √d) := by positivity
  have hw (v : Window d) : v.val ∈ Icc (2*(1/(8*√d))) (10/√d) := by
    rw [show 2*(1/(8*√d)) = 1/(4*√d) by ring]
    exact v.property
  choose r hr using fun (x : Bits) (v : Window d) => coeff.solve x hl.le hu (hw v)
  have ht (t : Domain d) : 0 < t.val := hl.trans_le t.property.1
  have valid (t : Domain d) : t.val ∈ Icc (0:ℝ) (1/1000) :=
    ⟨(ht t).le,t.property.2.trans hu⟩
  let G := fun (x : Bits) (t : Domain d) => t.val * green a x t
  have cg : Continuous (fun p : Bits × Domain d => G p.1 p.2) :=
    (continuous_subtype_val.comp continuous_snd).mul (coeff.joint hl.le hu)
  have inc : ∀ x, StrictMono (G x) := fun x => coeff.increasing x hl.le hu
  let obj := fun (v : Window d) (t : Domain d) => B v.val + c/t.val
  have ho : Continuous (fun p : Window d × Domain d => obj p.1 p.2) := by
    rw [continuousOn_iff_continuous_domRestrict] at hb
    exact (hb.comp continuous_fst).add (continuous_const.div
      (continuous_subtype_val.comp continuous_snd) (fun p => (ht p.2).ne'))
  have de : ∀ v, StrictAnti (obj v) := by
    intro v t s h
    exact add_lt_add_right (div_lt_div_of_pos_left hc (ht t) h) _
  have att (x : Bits) : ∃ v, obj v (r x v) = m x := by
    obtain ⟨w,hw',t,ht',he,hy⟩ := (hmin x).1
    let v : Window d := ⟨w,hw'⟩
    have e : r x v = (⟨t,ht'⟩ : Domain d) := (inc x).injective ((hr x v).trans he.symm)
    exact ⟨v, by rw [e]; exact hy.symm⟩
  have lb (x : Bits) (v : Window d) : m x ≤ obj v (r x v) :=
    (hmin x).2 ⟨v.val,v.property,(r x v).val,(r x v).property,hr x v,rfl⟩
  have mg : ∀ x y, x ≤ y → ∀ t, G x t ≤ G y t := by
    intro x y h t
    exact mul_le_mul_of_nonneg_left ((coeff.summable x (valid t)).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_right (coeff.mono _ _ h n) (pow_nonneg (ht t).le n))
      (coeff.summable y (valid t))) (ht t).le
  have ov (i : ℕ) (u : Bits) (t : Domain d) : G (firstChild i u) t < G (secondChild i u) t :=
    mul_lt_mul_of_pos_left (overlap hd hk hlarge gain i u
      ⟨t.property.1,t.property.2.trans hu⟩) (ht t)
  apply inverse_interpolation G cg inc Subtype.val continuous_subtype_val r hr obj ho de m att lb mg
    (fun n u t => (ov n u t).le)
  intro t
  exact lt_of_le_of_lt (mg _ _ (fun i => by simp) t)
    ((ov 0 (fun _ => false) t).trans_le (mg _ _ (fun i => by simp) t))

end SpectralRadii
