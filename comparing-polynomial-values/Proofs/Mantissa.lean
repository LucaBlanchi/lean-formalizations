module

public import Proofs.Shadow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Avoid near-resonance between squaring a sum and a fixed multiplier.
The length budget is sampled on a geometric progression whose initial
mantissa avoids a countable set. This uses only the eventual cost bound. -/
@[expose] public noncomputable section
namespace AMC
open Filter Set Topology

def NaturalScale (x : ℝ) : Prop := ∃ n k : ℕ, x = lg n / 2^k

def Generic (τ : ℝ) : Prop :=
  2 < τ ∧ ∀ x y, NaturalScale x → NaturalScale y → ∀ i : ℕ, x ≠ y + τ / 2^i

lemma generic_exists : ∃ τ : ℝ, Generic τ := by
  let f : (ℕ × ℕ) × (ℕ × ℕ) × ℕ → ℝ := fun ((a,b),(c,d),i) =>
    (lg a / 2^b - lg c / 2^d) * 2^i
  by_contra! h
  have sub : (univ : Set ℝ) ⊆ Set.range (fun z => f z - 3) ∪ Set.range (fun z => 3 - f z) := by
    intro x _
    have exh (z : ℝ) (hz : 2 < z) : z ∈ Set.range f := by
      have hh := h z
      unfold Generic at hh
      push Not at hh
      obtain ⟨_,_,⟨a,b,rfl⟩,⟨c,d,rfl⟩,i,e⟩ := hh hz
      exact ⟨((a,b),(c,d),i), by change (_ - _) * _ = _;rw [sub_eq_iff_eq_add'.mpr e, div_mul_cancel₀ _ (by positivity)]⟩
    rcases le_total 0 x with hx|hx
    · obtain ⟨i,e⟩ := exh (x+3) (by linarith)
      exact .inl ⟨i,by linarith⟩
    obtain ⟨i,e⟩ := exh (3-x) (by linarith)
    exact .inr ⟨i,by linarith⟩
  exact not_countable_univ (((countable_range _).union (countable_range _)).mono sub)

lemma NaturalScale.div_pow {x : ℝ} (h : NaturalScale x) (p : ℕ) :
    NaturalScale (x / 2^p) := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨u,v+p,by rw [pow_add,div_div]⟩

lemma NaturalScale.zero : NaturalScale 0 := ⟨1,0,by simp [lg]⟩

lemma near_two {α : Type*} [SemilatticeSup α] [Nonempty α]
    {f g e : α → ℝ} {a b τ : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (he : Tendsto e atTop (𝓝 0)) (gen : Generic τ)
    (ha : NaturalScale a) (hb : NaturalScale b) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, |f n - (g n / 2^i + τ / 2^j)| ≤ e n →
      a = b / 2^i ∨ a = 0 := by
  apply uniform_nat
  · have hx := (hf.comp (along_fst (β := ℕ))).sub (vanishing (hg.comp along_fst) along_snd)
    apply uniform_nat
    · have hτ := vanishing (tendsto_const_nhds (x:=τ)) (along_snd (α:=α × ℕ))
      filter_upwards [near_limit (hx.comp along_fst) hτ ((he.comp along_fst).comp along_fst)]
        with z h hclose
      right
      rw [← sub_sub] at hclose
      simpa using h hclose
    intro j
    filter_upwards [near_limit hx (tendsto_const_nhds (x:=τ/2^j)) (he.comp along_fst)]
      with z h hclose
    rw [← sub_sub] at hclose
    exact (gen.2 a 0 ha .zero j (sub_eq_iff_eq_add'.mp (h hclose))).elim
  intro i
  have hx := hf.sub (hg.div_const (2^i))
  apply uniform_nat
  · have hτ := vanishing (tendsto_const_nhds (x:=τ)) (along_snd (α:=α))
    filter_upwards [near_limit (hx.comp along_fst) hτ (he.comp along_fst)] with z h hclose
    rw [← sub_sub] at hclose
    exact .inl (sub_eq_zero.mp (h hclose))
  intro j
  filter_upwards [near_limit hx (tendsto_const_nhds (x:=τ/2^j)) he] with z h hclose
  rw [← sub_sub] at hclose
  exact (gen.2 a _ ha (hb.div_pow i) j (sub_eq_iff_eq_add'.mp (h hclose))).elim

lemma ratio_estimate (ε M : ℝ) (hp : 0 < ε) (hm : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ u v h : ℕ, 0 < v → v ≤ u →
      ε ≤ (lg (u+v)-lg u)*2^h → (lg (u+v)-lg u)*2^h ≤ M →
      |(lg (u+v)-lg v) - h| ≤ L := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let A := 1/(c*M)
  let B := 2/(c*ε)
  have hA : 0 < A := by dsimp [A];positivity
  have hB : 0 < B := by dsimp [B];positivity
  refine ⟨|Real.logb 2 A| + |Real.logb 2 B| + 1,by positivity,?_⟩
  intro u v h hv hvu lo up
  have hu : 0 < u := hv.trans_le hvu
  let x : ℝ := (u+v : ℕ)
  let d := lg (u+v) - lg u
  have xp : 0 < x := by unfold x;positivity
  have el : Real.log x - Real.log u = d*c := by
    unfold d lg Real.logb x c
    rw [←sub_div,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have low : (v:ℝ) ≤ d*c*x := by
    have := Real.log_le_sub_one_of_pos (show 0 < (u:ℝ) / x by positivity)
    rw [Real.log_div (by positivity) xp.ne'] at this
    have e : 1 - d*c ≤ (u:ℝ)/x := by linarith
    have f := (le_div_iff₀ xp).mp e
    have eq : x = (u:ℝ)+v := by simp [x]
    linarith
  have high : d*c*x ≤ 2*v := by
    have := Real.log_le_sub_one_of_pos (show 0 < x/(u:ℝ) by positivity)
    rw [Real.log_div xp.ne' (by positivity)] at this
    have e : d*c + 1 ≤ x/(u:ℝ) := by linarith
    have f := (le_div_iff₀ (by positivity : 0 < (u:ℝ))).mp e
    have eq : x = (u:ℝ)+v := by simp [x]
    have hn : 0 ≤ d*c := by exact nonneg_of_mul_nonneg_left (le_trans (by positivity) low) xp
    have le : x ≤ 2*u := by rw [eq]; exact_mod_cast (show u+v ≤ 2*u by omega)
    linarith [mul_le_mul_of_nonneg_left le hn]
  let z := x/((v:ℝ)*2^h)
  have zp : 0 < z := by dsimp [z];positivity
  have l : A ≤ z := by
    apply (div_le_div_iff₀ (by positivity : 0 < c*M) (by positivity : 0 < (v:ℝ)*2^h)).mpr
    change d * 2^h ≤ M at up
    linarith [mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ (2:ℝ)^h),
      mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ c*x)]
  have u' : z ≤ B := by
    apply (div_le_div_iff₀ (by positivity : 0 < (v:ℝ)*2^h) (by positivity : 0 < c*ε)).mpr
    change ε ≤ d * 2^h at lo
    linarith [mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (2:ℝ)^h),
      mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ c*x)]
  have le := (Real.logb_le_logb (b:=2) (by norm_num) hA zp).mpr l
  have ge := (Real.logb_le_logb (b:=2) (by norm_num) zp hB).mpr u'
  have eq : Real.logb 2 z = (lg (u+v) - lg v) - h := by
    rw [show z = _ from rfl,Real.logb_div xp.ne' (by positivity),
      Real.logb_mul (by positivity) (by positivity),Real.logb_pow]
    have e : Real.logb 2 2 = 1 := by simp
    rw [e,mul_one,← sub_sub]
    rfl
  rw [←eq]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.logb 2 A),abs_nonneg (Real.logb 2 B)],
    by linarith [le_abs_self (Real.logb 2 B),abs_nonneg (Real.logb 2 A)]⟩

end AMC
