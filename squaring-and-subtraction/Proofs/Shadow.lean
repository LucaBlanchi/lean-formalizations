module

public import Proofs.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A multiplicative shadow of any near-optimal sequence.
A sufficiently close power-of-two shadow forces an exact large power of two below a cut. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {a b : ℕ → ℕ} {r K c U Q : ℕ}

def Shadow (a b : ℕ → ℕ) (r K : ℕ) : Prop :=
  (∀ i ≤ r, 0 < b i ∧ b i ≤ a i) ∧
  ∀ i < r, K ≤ i →
    (∃ j ≤ i, b (i+1) = b j ∧ a j ≤ a (i+1)) ∨
    (∃ j ≤ i, ∃ k ≤ i, b (i+1) = b j * b k ∧ a (i+1) = a j * a k)

theorem nat_shadow {y : ℕ → ℝ} (ha : Chain a r) (hy0 : y 0 = 0)
    (hy : ∀ i < r, Compatible a y K i) :
    ∃ b, Shadow a b r K ∧ ∀ i ≤ r, lg (b i) = y i := by
  obtain ⟨p,l,_,hp,hm,hb,_⟩ := compress ha hy0 hy le_rfl
  have rep (i : ℕ) : ∃ t, i ≤ r → 0 < t ∧ t ≤ a i ∧ lg t = y i := by
    by_cases hi : i ≤ r
    · obtain ⟨j,hj,e⟩ := hm i hi
      have h := hp.pos hj
      refine ⟨_,fun _ => ⟨h,?_,e⟩⟩
      by_contra! hlt
      have hgt : lg (a i) < lg (p j) := by
        unfold lg
        exact Real.logb_lt_logb (by norm_num) (by exact_mod_cast ha.pos hi)
          (by exact_mod_cast hlt)
      exact hgt.not_ge (e.le.trans (hb i hi))
    exact ⟨0,fun h => (hi h).elim⟩
  choose b h using rep
  refine ⟨b,⟨fun i hi => ⟨(h i hi).1,(h i hi).2.1⟩,?_⟩,fun i hi => (h i hi).2.2⟩
  intro i hi hK
  rcases hy i hi with ⟨j,hj,e,le⟩|⟨j,hj,k,hk,op⟩
  · have hjr : j ≤ r := by omega
    exact .inl ⟨j,hj,lg_inj (h _ hi).1 (h _ hjr).1
      (by rw [(h _ hi).2.2,(h _ hjr).2.2,e]),le⟩
  rcases op with ⟨e,he⟩|⟨hno,_⟩
  · have hjr : j ≤ r := by omega
    have hkr : k ≤ r := by omega
    have pp := (h j hjr).1
    have pq := (h k hkr).1
    exact .inr ⟨j,hj,k,hk,lg_inj (h _ hi).1 (Nat.mul_pos pp pq)
      (by rw [lg_prod pp pq,(h _ hi).2.2,(h _ hjr).2.2,(h _ hkr).2.2,he]),e⟩
  omega

def Aligned (b : ℕ → ℕ) (r J : ℕ) : Prop :=
  ∀ i ≤ r, ∀ e : ℕ, b i = 2^e → 2^(i-J) ∣ e

theorem limit_shadow {x : ℝ} (hx : 0 < x)
    {A : ℕ → ℕ → ℕ} {R : ℕ → ℕ}
    (hc : ∀ n, Chain (A n) (R n))
    (ht : Tendsto (fun n => scale (A n) (R n)) atTop (𝓝 x)) :
    ∃ K J : ℕ, ∃ᶠ i in atTop, ∃ b, Shadow (A i) b (R i) K ∧ lg (b (R i)) = x * 2^(R i) ∧
      Aligned b (R i) J := by
  obtain ⟨K,J,hK⟩ := limit_project hx hc ht
  refine ⟨K,J,hK.mono ?_⟩
  rintro i ⟨y,h0,hy,e,hd⟩
  obtain ⟨b,hb,he⟩ := nat_shadow (hc i) h0 hy
  refine ⟨b,hb,(he _ le_rfl).trans e,fun l hl v hv => hd l hl v ?_⟩
  rw [← he l hl,hv,lg_pow,lg_two,mul_one]

def PowerTwo (x : ℕ) : Prop := ∃ k : ℕ, x = 2^k

theorem PowerTwo.of_dvd {x y : ℕ} (h : PowerTwo y) (hd : x ∣ y) : PowerTwo x := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨l,hl⟩

theorem PowerTwo.sq {x : ℕ} (h : PowerTwo x) : PowerTwo (x^2) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k*2,(pow_mul _ _ _).symm⟩

theorem close_factor {u v x y : ℕ} (hy : 0 < y) (hvy : y ≤ v)
    (h : u*v*Q < x*y*(Q+1)) : u*Q < x*(Q+1) := by
  apply (Nat.mul_lt_mul_right hy).mp
  calc
    _ = u*y*Q := by ring
    _ ≤ u*v*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvy)
    _ < x*y*(Q+1) := h
    _ = _ := by ring

theorem Shadow.anchor (h : Shadow a b r K) (hK : K ≤ c) (hU : 0 < U)
    (hq : ∀ i ≤ c, a i ≤ Q) (hbig : U^(2^(r-c)) < b r)
    (hp : PowerTwo (b r)) (hclose : a r*Q < b r*(Q+1)) :
    ∃ i ≤ c, U < a i ∧ PowerTwo (a i) ∧ a i = b i := by
  by_contra! hno
  have ub (i : ℕ) (hi : i ≤ r) (hp : PowerTwo (b i)) (hcl : a i*Q < b i*(Q+1)) :
      b i ≤ U^(2^(i-c)) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hcut : i ≤ c
      · have hb := (h.1 i hi).2
        have eq : a i = b i := by
          by_contra hh
          have hm := Nat.mul_le_mul_right Q (by omega : b i+1 ≤ a i)
          rw [Nat.add_mul,one_mul] at hm
          rw [Nat.mul_add,mul_one] at hcl
          have := hq i hcut
          omega
        rw [Nat.sub_eq_zero_of_le hcut,pow_zero,pow_one,← eq]
        exact le_of_not_gt (fun hl => hno i hcut hl (eq.symm ▸ hp) eq)
      obtain _|i := i
      · omega
      have parent (j : ℕ) (hj : j ≤ i) (hpj : PowerTwo (b j))
          (hcj : a j*Q < b j*(Q+1)) : b j ≤ U^(2^(i-c)) :=
        (ih j (by omega) (by omega) hpj hcj).trans (Nat.pow_le_pow_right hU
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show i.succ-c = i-c+1 by omega,pow_succ,pow_mul,sq]
      rcases h.2 i hi (by omega) with ⟨j,hj,e,hle⟩|⟨j,hj,k,hk,e,ea⟩
      · rw [e] at hp hcl ⊢
        exact (parent j hj hp ((Nat.mul_le_mul_right _ hle).trans_lt hcl)).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      rw [e] at hp hcl ⊢
      rw [ea] at hcl
      have hj' := h.1 j (by omega)
      have hk' := h.1 k (by omega)
      exact Nat.mul_le_mul
        (parent j hj (hp.of_dvd (dvd_mul_right _ _)) (close_factor hk'.1 hk'.2 hcl))
        (parent k hk (hp.of_dvd (dvd_mul_left _ _)) (close_factor hj'.1 hj'.2
          (by rwa [mul_comm (a k),mul_comm (b k)])))
  exact hbig.not_ge (ub r le_rfl hp hclose)

end AMC
