module

public import Proofs.Stabilize.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Residual integer factors. At any bounded magnified scale their limits
remain dyadic logarithms, even across a sum of equally large terms. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology

variable {x y i j q : Seq} {u : ℕ → ℝ}

lemma classify_shift (v : ℝ) (hv : DyadicLog v) (p : 0 < v) (l : Lim u v)
    (i j : Seq) (C : ℝ) (bound : ∀ᶠ n in F, u n / 2^i n * 2^j n ≤ C) :
    Classified (fun n => u n / 2^i n * 2^j n) := by
  rcases split_event (fun n => i n ≤ j n) with e|e
  · rcases finite_offset e with ⟨k,eq⟩|large
    · refine ⟨_,hv.scale k,(l.mul_const _).congr' ?_⟩
      filter_upwards [eq] with n hn
      rw [hn,pow_add];field_simp
    have hl := (tiny large).const_mul C
    rw [mul_zero] at hl
    obtain ⟨n,h₁,h₂,h₃⟩ := (e.and (bound.and (hl.eventually_lt l p))).exists
    rw [← Nat.add_sub_of_le h₁,pow_add] at h₂
    exact (h₃.not_ge (by field_simp at h₂ ⊢;linarith)).elim
  have le : ∀ᶠ n in F, j n ≤ i n := e.mono (fun _ h => le_of_not_ge h)
  rcases finite_offset le with ⟨k,eq⟩|large
  · refine ⟨_,hv.shift k,(l.div_const _).congr' ?_⟩
    filter_upwards [eq] with n hn
    rw [hn,pow_add];field_simp
  refine ⟨0,log_zero,(vanishing l large).congr' ?_⟩
  filter_upwards [le] with n hn
  conv_rhs => rw [←Nat.add_sub_of_le hn,pow_add]
  field_simp

lemma Controlled.dropped (x i j q : Seq)
    (le : ∀ᶠ n in F, i n ≤ j n)
    (h : (∀ᶠ n in F, x n = 1) ∨ ∃ v, DyadicLog v ∧ 0 < v ∧ Lim (fun n => lg (x n) / 2^i n) v) :
    Controlled x j q := by
  intro C b
  rcases h with one|⟨v,hv,p,l⟩
  · refine Classified.zero.congr ?_
    filter_upwards [one] with n hn
    simp [zoom,hn]
  have e : (fun n => lg (x n) / 2^i n / 2^(j n-i n) * 2^q n) =ᶠ[F] zoom x j q := by
    filter_upwards [le] with n hn
    rw [scale_eq hn];rfl
  exact (classify_shift v hv p l (fun n => j n-i n) q C
    ((e.and b).mono fun _ h => h.1.trans_le h.2)).congr e

lemma Controlled.mul (h : Controlled x i q) (g : Controlled y i q)
    (p : ∀ᶠ n in F, 0 < x n) (r : ∀ᶠ n in F, 0 < y n) :
    Controlled (fun n => x n*y n) i q := by
  intro C b
  have e : (fun n => zoom x i q n + zoom y i q n) =ᶠ[F] zoom (fun n => x n*y n) i q := by
    filter_upwards [p,r] with n a d
    unfold zoom;rw [lg_prod a d,add_div,add_mul]
  refine ((h C ?_).add (g C ?_)).congr e
  · filter_upwards [e,b,r] with n en bn rn
    exact (le_add_of_nonneg_right (zoom_le rn)).trans (en.trans_le bn)
  filter_upwards [e,b,p] with n en bn pn
  exact (le_add_of_nonneg_left (zoom_le pn)).trans (en.trans_le bn)

lemma zoom_mono {n : ℕ} (a : 0 < x n) (b : x n ≤ y n) : zoom x i q n ≤ zoom y i q n :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (lg_mono a b) (by positivity)) (by positivity)

lemma close_max (h : Controlled x i q) (p : ∀ᶠ n in F, 0 < x n) (r : ∀ᶠ n in F, y n ≤ x n)
    (s : Large (fun n => i n-q n)) :
    Controlled (fun n => x n+y n) i q := by
  intro C b
  have le : ∀ᶠ n in F, zoom x i q n ≤ zoom (fun n => x n+y n) i q n :=
    p.mono fun n pn => zoom_mono pn (Nat.le_add_right _ _)
  obtain ⟨v,d,t⟩ := h C ((le.and b).mono fun _ h => h.1.trans h.2)
  have up : Lim (fun n => zoom x i q n + 1 / 2^(i n-q n)) v := by
    simpa using t.add (tiny s)
  refine ⟨v,d,tendsto_of_tendsto_of_tendsto_of_le_of_le' t up le ?_⟩
  filter_upwards [p,r,s.eventually (eventually_gt_atTop 0)] with n pn rn sn
  have l := lg_mono (Nat.add_pos_left pn (y n)) (by omega : x n+y n ≤ 2*x n)
  rw [lg_prod (by decide) pn,lg_two] at l
  have e : i n = q n + (i n-q n) := by omega
  unfold zoom
  rw [show 1 / (2:ℝ)^(i n-q n) = 1/2^i n * 2^q n by
    conv_rhs => rw [e,pow_add]
    field_simp,←add_mul,←add_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)

lemma Controlled.add (h : Controlled x i q) (g : Controlled y i q)
    (p : ∀ᶠ n in F, 0 < x n) (r : ∀ᶠ n in F, 0 < y n) :
    Controlled (fun n => x n+y n) i q := by
  rcases dichotomy (fun n => i n-q n) with ⟨k,e⟩|l
  · intro C b
    obtain ⟨K,hK⟩ := exists_nat_gt (C*2^k)
    have ub : ∀ᶠ n in F, x n+y n ≤ 2^K := by
      filter_upwards [e,b,p] with n en bn pn
      have z : i n ≤ q n+k := by omega
      have a : lg (x n+y n) ≤ lg (2^K) := by
        rw [lg_pow,lg_two,mul_one]
        refine le_trans ?_ hK.le
        have u := mul_le_mul_of_nonneg_right bn (by positivity : 0 ≤ (2:ℝ)^k)
        refine le_trans ?_ u
        unfold zoom
        rw [mul_assoc,←pow_add]
        exact (div_mul_cancel₀ _ (by positivity : (2:ℝ)^(i n) ≠ 0)).symm.le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) z)
            (div_nonneg (lg_nonneg (by omega)) (by positivity)))
      exact_mod_cast (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
        (by positivity) (by positivity)).mp a
    obtain ⟨m,hm⟩ := stable_value (s:=fun n => x n+y n) ub
    obtain ⟨n,hn,ne⟩ := (hm.and (p.and r)).exists
    have big : 1 < m := by omega
    refine Controlled.dropped (fun n => x n+y n) (fun _ => 0) i q
      (Eventually.of_forall fun _ => Nat.zero_le _)
      (.inr ⟨lg m,⟨m,0,by omega,by simp⟩,lg_pos big,?_⟩) C b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm] with n hn
    simp [hn]
  rcases eventually_or (P:=fun n => y n ≤ x n) (Q:=fun n => x n ≤ y n)
      (Eventually.of_forall fun _ => le_total _ _) with a|a
  · exact close_max h p a l
  simpa only [add_comm] using close_max g r a l

end AMC.Stabilize
