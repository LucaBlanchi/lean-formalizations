module
public import Proofs.Density
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}
open Real
variable {B : Set ℕ} [DecidablePred (· ∈ B)] {d b : ℕ}


theorem band_large (u : 2 < d)
    (b : 0 < limsup (fun y : ℕ => (count B y:ℝ) / y.primeCounting) atTop) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ R : ℕ in atTop, c * (R:ℝ)^d ≤ ((band B R d).card:ℝ)*log R := by
  obtain ⟨c,hc,v⟩ := thin d (by omega) b
  refine ⟨c/2,half_pos hc,?_⟩
  apply (v.and_eventually ((small_error 1 1 u (half_pos hc)).and (eventually_gt_atTop 0))).mono
  rintro R ⟨y,e,r⟩
  have t := e (R^d) (by simp)
  rw [one_mul,Nat.cast_pow,div_lt_iff₀ (by positivity)] at t
  have l : count B (R^d) ≤ R + (band B R d).card := by
    have f : (Icc 1 (R^d)).filter (· ∈ B) ⊆ Icc 1 R ∪ band B R d := by
      intro x hx
      obtain ⟨h,hb⟩ := mem_filter.mp hx
      obtain ⟨p,q⟩ := mem_Icc.mp h
      by_cases a : x ≤ R
      · exact mem_union_left _ (mem_Icc.mpr ⟨p,a⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,q⟩,hb⟩)
    simpa [count] using (card_le_card f).trans (card_union_le _ _)
  have f : (count B (R^d):ℝ) ≤ R + ((band B R d).card:ℝ) := by exact_mod_cast l
  have g : (R:ℝ) * log R ≤ R^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by positivity)
  linarith [mul_le_mul_of_nonneg_right f (log_natCast_nonneg R)]

def bucket (B : Set ℕ) [DecidablePred (· ∈ B)] (R d W b : ℕ) :=
  (band B R d).filter (fun n => n%W=b)

theorem pigeon (h : ∀ n ∈ B, Nat.Prime n) (p : 0 < W) (l : W ≤ R) (d : ℕ) :
    ∃ b, (band B R d).card ≤ W.totient * (bucket B R d W b).card := by
  let S := (range W).filter W.Coprime
  have ne : S.Nonempty := card_pos.mp (Nat.totient_pos.mpr p)
  have m (n) (hn : n ∈ band B R d) : n%W ∈ S := by
    obtain ⟨x,e⟩ := mem_filter.mp hn
    have k := (mem_Icc.mp x).1
    have cop : Nat.Coprime n W :=
      (h n e).coprime_iff_not_dvd.mpr fun g => (show W < n by omega).not_ge (Nat.le_of_dvd p g)
    have t : Nat.Coprime W (n%W) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]
      exact cop
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),t⟩
  obtain ⟨b,_,u⟩ := S.exists_max_image (fun b => (bucket B R d W b).card) ne
  refine ⟨b,?_⟩
  have q := sum_le_sum u
  unfold bucket at q
  have e := sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [sum_const,smul_eq_mul,e] at q
  exact q

def size (W R d : ℕ) := 2*(R^d/W+1)
instance sizeNe (W R d) : NeZero (size W R d) := ⟨by unfold size; positivity⟩

theorem size_bounds (p : 0 < W) (l : W ≤ R) (g : 0 < d) :
    R^d ≤ W * size W R d ∧ W * size W R d ≤ 4 * R^d := by
  unfold size
  have e := Nat.lt_mul_div_succ (R^d) p
  have q := Nat.mul_div_le (R^d) W
  have f := l.trans (Nat.le_self_pow g.ne' R)
  constructor <;> nlinarith

end SimplexRemoval.Sieve
