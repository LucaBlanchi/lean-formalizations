module
public import Proofs.Band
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


def goodSet (B : Set ℕ) [DecidablePred (· ∈ B)] (R W b N : ℕ) [NeZero N] :=
  univ.filter (fun x : ZMod N => 2*x.val < N ∧ R < W*x.val+b ∧ W*x.val+b ∈ B)

theorem bucket_bound (B : Set ℕ) [DecidablePred (· ∈ B)] (R W d b) :
    (bucket B R d W b).card ≤ (goodSet B R W b (size W R d)).card := by
  let f (n : ℕ) := ((n/W:ℕ) : ZMod (size W R d))
  have small (n) (hn : n ∈ bucket B R d W b) : 2*(n/W) < size W R d := by
    have q := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
    have t := Nat.div_le_div_right q (c:=W)
    unfold size; omega
  have g (n) (hn : n ∈ bucket B R d W b) : (f n).val = n/W :=
    ZMod.val_natCast_of_lt (by have := small n hn; omega)
  have e (n) (hn : n ∈ bucket B R d W b) : W*(f n).val+b = n := by
    rw [g n hn,← (mem_filter.mp hn).2,Nat.add_comm,Nat.mod_add_div]
  refine card_le_card_of_injOn f (fun n hn => ?_) ?_
  · obtain ⟨t,h⟩ := mem_filter.mp (mem_filter.mp hn).1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [e n hn,g n hn]
    exact ⟨small n hn,(mem_Icc.mp t).1,h⟩
  intro i hi j hj eq
  exact (e i hi).symm.trans (by rw [eq,e j hj])

variable [NeZero N]
def sampleWeight (B : Set ℕ) [DecidablePred (· ∈ B)] (R w b N : ℕ) [NeZero N] (x : ZMod N) :=
  if x ∈ goodSet B R (primorial w) b N then ratio w * log R else 0

theorem sample_bounds (h : ∀ n ∈ B, Nat.Prime n) (r : 0 < R) (w b : ℕ) (x : ZMod N) :
    0 ≤ sampleWeight B R w b N x ∧ sampleWeight B R w b N x ≤ (R:ℝ) ∧
    sampleWeight B R w b N x ≤ weight (large w R) R (primorial w) b x := by
  have l := weight_nn (largePrime w R) r (primorial w) b x
  unfold sampleWeight; split
  next v =>
    obtain ⟨_,e,q⟩ := (mem_filter.mp v).2
    rw [prime_weight (largePrime _ _) (fun _ z => large_le z) r (h _ q) e]
    have f : ratio w ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) (by positivity)
    exact ⟨mul_nonneg (ratio_pos w).le (log_natCast_nonneg _),
      (mul_le_of_le_one_left (log_natCast_nonneg _) f).trans
        ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)),height_lower _ _⟩
  exact ⟨le_rfl,by positivity,l⟩

theorem sample_mass (r : primorial w ≤ R) (t : 0 < d) {c : ℝ} (p : 0 < c)
    (e : c * (R:ℝ)^d ≤ ((band B R d).card:ℝ)*log R)
    (u : (band B R d).card ≤ (primorial w).totient * (bucket B R d (primorial w) b).card) :
    c/4 ≤ 𝔼 x, sampleWeight B R w b (size (primorial w) R d) x := by
  let N := size (primorial w) R d
  let W := primorial w
  have v := u.trans (Nat.mul_le_mul_left _ (bucket_bound B R W d b))
  have l : ((band B R d).card:ℝ) ≤ W.totient * ((goodSet B R W b N).card:ℝ) := by exact_mod_cast v
  have k := e.trans (mul_le_mul_of_nonneg_right l (log_natCast_nonneg _))
  have a : (W:ℝ)*N ≤ 4*(R:ℝ)^d := by exact_mod_cast (size_bounds (primorial_pos w) r t).2
  have pw : (0:ℝ) < W := by exact_mod_cast primorial_pos w
  have pn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [sampleWeight,← sum_filter,sum_const,nsmul_eq_mul,ratio,filter_mem_eq_inter,univ_inter]
  change c/4 ≤ ((goodSet B R W b N).card:ℝ) * ((W.totient:ℝ)/W * log R)/N
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left a p.le]

end SimplexRemoval.Sieve
