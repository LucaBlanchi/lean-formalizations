module

public import Proofs.Ping

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

open FreeGroup

variable {n : ℕ}

lemma ping {z : ℚ} (hz : Exterior n z) (L : List (Letter n)) (l : Letter n)
    (h : IsReduced (l::L)) : ∃ y : ℚ, perm n (mk (l::L)) (some z) = some y ∧
    Region l y ∧ y ≠ z := by
  induction L generalizing l with
  | nil =>
    rw [cons_lemma,show mk ([] : List (Letter n)) = 1 from rfl,mul_one]
    exact advance hz (compat_start hz _)
  | cons k L ih =>
    obtain ⟨hl,ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨x,hx,hk,_⟩ := ih k ht
    rw [cons_lemma,_root_.map_mul,Equiv.Perm.mul_apply,hx]
    exact advance hz (compatible hl hk z)

def Fixed (n : ℕ) (p : Point) := ∃ w : W n, w ≠ 1 ∧ perm n w p = p

lemma exterior_free {z : ℚ} (hz : Exterior n z) : ¬ Fixed n (some z) := by
  rintro ⟨w,hn,h⟩
  have he : mk w.toWord = w := mk_toWord
  have hr := isReduced_toWord (x:=w)
  revert he hr
  all_goals cases w.toWord with
  | nil => exact fun he _ => hn he.symm
  | cons l L =>
    intro he hr
    obtain ⟨y,e,_,hy⟩ := ping hz L l hr
    rw [he,h] at e
    exact hy (Option.some.inj e.symm)

theorem faithful (n : ℕ) : Function.Injective (perm n) := by
  intro u v h
  by_contra hn
  apply exterior_free (z:=0) (n:=n)
  · refine ⟨le_rfl,M_pos n,?_⟩
    intro s
    rw [zero_sub,abs_neg]
    exact (show (1:ℚ) ≤ 10 by norm_num).trans ((mark_bounds s).1.trans (le_abs_self _))
  exact ⟨u⁻¹*v,mt inv_mul_eq_one.mp hn,by simp [h]⟩

lemma push_fixed {p : Point} (h : Fixed n p) (v : W n) : Fixed n (perm n v p) := by
  obtain ⟨w,hw,e⟩ := h
  exact ⟨v*w*v⁻¹,fun he => hw ((MulAut.conj v).injective (he.trans (_root_.map_one _).symm)),by simp [e]⟩

def Cusp (n : ℕ) (p : Point) := ∃ w : W n, perm n w none = p

lemma push_cusp {p : Point} (h : Cusp n p) (v : W n) : Cusp n (perm n v p) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨v*w,by simp⟩

lemma tr_ne (n : ℕ) : tr n ≠ 1 := by
  intro h
  have he := tr_apply (n:=n) 0
  simp [h] at he
  exact (M_pos n).ne he

lemma cusp_fixed {p : Point} (h : Cusp n p) : Fixed n p := by
  obtain ⟨w,rfl⟩ := h
  exact push_fixed ⟨tr n,tr_ne n,tr_fix⟩ w

lemma close {x : ℚ} (h : Fixed n (some x)) :
    ∃ s : Slot n, ∃ k : ℤ, |x - 10*(tag s k:ℚ)| < 1 := by
  let k := ⌊x / M n⌋
  have hp := M_pos n
  have hu : k * M n ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hl : x < ((k:ℚ)+1)*M n := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hh := push_fixed h (tr n ^ (-k))
  rw [tr_shift,Int.cast_neg,neg_mul,← sub_eq_add_neg] at hh
  have : ¬ Exterior n (x - k*M n) := fun he => exterior_free he hh
  have e : ¬ ∀ s : Slot n, 1 ≤ |x - k*M n - mark s| :=
    fun ha => this ⟨by linarith, by linarith,ha⟩
  push Not at e
  obtain ⟨s,h⟩ := e
  exact ⟨s,k,by rw [tag_eq,add_comm,← sub_sub]; exact h⟩

lemma fixed_rat (a b : ℤ) (hb : b ≠ 0) (h : Fixed n (some ((a:ℚ)/b))) :
    Cusp n (some ((a:ℚ)/b)) := by
  induction b using WellFounded.induction (measure (fun b : ℤ => b.natAbs)).wf generalizing a with
  | h b ih =>
    obtain ⟨s,k,hs⟩ := close h
    let x := (a:ℚ)/b
    let z := x - k*M n
    have e : perm n (tr n ^ (-k)) (some x) = some z := by
      simp only [tr_shift,Int.cast_neg,neg_mul,sub_eq_add_neg,z]
    suffices Cusp n (some z) by
      rw [← e] at this
      simpa [x] using push_cusp this ((tr n ^ (-k))⁻¹)
    by_cases he : z = mark s
    · exact ⟨side s, by rw [he,side_inf]⟩
    let d := a - 10 * tag s k * b
    have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    have hd : (d:ℚ) = (z - mark s)*b := by
      dsimp only [d,z,x]
      push_cast
      rw [tag_eq]
      field_simp
      ring
    have hd' : d ≠ 0 := by
      have : (d:ℚ) ≠ 0 := hd.symm ▸ mul_ne_zero (sub_ne_zero.mpr he) hb'
      exact_mod_cast this
    have hlt : d.natAbs < b.natAbs := by
      rw [tag_eq,add_comm,← sub_sub] at hs
      have h' : |(d:ℚ)| < |(b:ℚ)| := by
        rw [hd,abs_mul]
        exact mul_lt_of_lt_one_left (abs_pos.mpr hb') hs
      have h'' : |d| < |b| := by exact_mod_cast h'
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h''; exact_mod_cast h''
    let w := side (opp s)
    let c := 10 * pos (opp s) * d - b
    have hw : perm n w (some z) = some ((c:ℚ)/d) := by
      rw [side_apply,show opp (opp s) = s from by simp [opp]]
      · congr 1
        dsimp only [c]
        push_cast
        rw [hd]
        rw [show (10:ℚ)*pos (opp s) = mark (opp s) from rfl]
        have := sub_ne_zero.mpr he
        field_simp
      · simpa [opp] using he
    have hfix := push_fixed h (tr n ^ (-k))
    rw [e] at hfix
    have hstep := push_fixed hfix w
    rw [hw] at hstep
    have hh := ih d hlt c hd' hstep
    rw [← hw] at hh
    simpa using push_cusp hh w⁻¹

theorem fixed_cusp {p : Point} (h : Fixed n p) : Cusp n p := by
  cases p with
  | none => exact ⟨1,by simp⟩
  | some x =>
    have hh := fixed_rat (n:=n) x.num x.den (by exact_mod_cast x.den_pos.ne')
    rw [Int.cast_natCast,Rat.num_div_den] at hh; exact hh h

end ProfiniteFibres.Line
