module

public import Proofs.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness and common-length amplification. Products in the next lemma
preserve the entire payoff function on the simplex. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X I : Type} [Fintype X] {G : Games X} {p : X → ℝ} {a b : ℝ} {m n : ℕ}

theorem amplify (h : Closed G) {f : Word X m → ℝ} (hf : f ∈ G m) (k : ℕ) (hk : k ≠ 0) :
    ∃ g ∈ G (m*k), ∀ p : X → ℝ,payoff p g = (payoff p f)^k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases hz : k=0
    · subst k;rw [Nat.mul_zero,Nat.zero_add];exact ⟨_,hf,by simp⟩
    obtain ⟨g,hg,he⟩ := ih hz
    exact ⟨_,h.product hg hf,fun p => by rw [payoff_product,he,pow_succ]⟩

theorem common_length [Fintype I] [Nonempty I] {m : I → ℕ} (hm : ∀ i,0 < m i)
    (ha : 0 < a) (hab : a < b) :
    ∃ k : ℕ, 0 < k ∧ (∀ i,m i ∣ k) ∧ a^k < (Fintype.card I : ℝ)⁻¹*b^k := by
  have hb := ha.trans hab
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hcard) ((div_lt_one hb).mpr hab)
  let c := ∏ i,m i
  have hc : 0 < c := prod_pos fun i _ => hm i
  refine ⟨c*(n+1),by positivity,fun i => dvd_mul_of_dvd_left
    (dvd_prod_of_mem _ (mem_univ i)) _,?_⟩
  have hh : n ≤ c*(n+1) := by nlinarith
  have ht := (pow_le_pow_of_le_one (div_nonneg ha.le hb.le) ((div_lt_one hb).mpr hab).le hh).trans_lt hn
  rwa [div_pow,div_lt_iff₀ (pow_pos hb _)] at ht

theorem uniformize [Fintype I] [Nonempty I] (h : Closed G) {m : I → ℕ}
    (hm : ∀ i,0 < m i) (f : ∀ i,Word X (m i) → ℝ) (hf : ∀ i,f i ∈ G (m i))
    (ha : 0 < a) (hab : a < b)
    (cover : ∀ p,law p → ∃ i,b^(m i) ≤ payoff p (f i)) :
    ∃ k : ℕ,0 < k ∧ ∃ g ∈ G k,∀ p,law p → a^k < payoff p g := by
  obtain ⟨k,hk,hdiv,hk'⟩ := common_length hm ha hab
  have one (i : I) : ∃ g ∈ G k,∀ p, b^(m i) ≤ payoff p (f i) → b^k ≤ payoff p g := by
    obtain ⟨r,hr⟩ := hdiv i
    have hr' : r ≠ 0 := by intro hz;rw [hr,hz,mul_zero] at hk;omega
    rw [hr]
    obtain ⟨g,hg,he⟩ := amplify h (hf i) r hr'
    refine ⟨g,hg,fun p hp => ?_⟩
    rw [he,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (ha.trans hab).le _) hp r
  choose g hg he using one
  refine ⟨k,hk,mix g,h.uniform I g hg,fun p hp => ?_⟩
  obtain ⟨i,hi⟩ := cover p hp
  rw [payoff_mix]
  exact hk'.trans_le (mul_le_mul_of_nonneg_left ((he i p hi).trans
    (single_le_sum (f:=fun i => payoff p (g i))
      (fun j _ => le_payoff hp fun x => (h.bounded (hg j) x).1) (mem_univ i))) (by positivity))

theorem common_game [Nonempty X] (h : Closed G) (ha : 0 < a)
    (hh : ∀ p, law p → a < rate (prior G p)) :
    ∃ k : ℕ,0 < k ∧ ∃ g ∈ G k,∀ p,law p → a^k < payoff p g := by
  let P := {p : X → ℝ // law p}
  have hw (p : P) : ∃ (m : ℕ) (b : ℝ) (f : Word X m → ℝ),
      0 < m ∧ a < b ∧ f ∈ G m ∧ b^m < payoff p.val f := by
    obtain ⟨c,⟨_,m,hm,f,hf,he⟩,hc⟩ := (prior_regular h p.property).lt_iff.mp (hh _ p.property)
    obtain ⟨b,hb,hbc⟩ := exists_between hc
    exact ⟨m,b,f,hm,hb,hf,(pow_lt_pow_left₀ hbc (ha.trans hb).le hm.ne').trans_le he⟩
  choose m b f hm hb hf he using hw
  let U (i : P) := {p | b i ^ m i < payoff p (f i)}
  obtain ⟨s,hs⟩ := (compact_law X).elim_finite_subcover U
    (fun i => isOpen_lt continuous_const (continuous_payoff _))
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p,hp⟩,he _⟩)
  have hc (p) (hp : law p) : ∃ i : ↥s,b i.val ^ m i.val < payoff p (f i.val) := by
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact ⟨⟨i,hi⟩,hu⟩
  obtain ⟨p,hp⟩ := law_exists X
  obtain ⟨i,_⟩ := hc p hp
  have : Nonempty ↥s := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i : ↥s => b i.val) univ_nonempty
  refine uniformize (I:=↥s) h (m:=fun i => m i.val) (fun i => hm _) (fun i => f i.val)
    (fun i => hf _) ha (hb j.val) (fun p hp => ?_)
  obtain ⟨l,hl⟩ := hc p hp
  exact ⟨l, (pow_le_pow_left₀ (ha.trans (hb j.val)).le (hj l (mem_univ _)) _).trans hl.le⟩

end DirectProduct
