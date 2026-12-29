module

public import Proofs.Response
public import Proofs.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Regularity of squared transition amplitudes once the first positive
coefficient is affordable. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X A : Type} [Fintype X] {n t : ℕ} {enc : X → Cube A} {τ p F : Vec X}
    {f : Word X n → ℝ} {r : ℝ}

theorem payoff_signed (p F : Vec X) (f : Word X n → ℝ) :
    payoff (signed p F) f = payoff p (fun x => (∏ i,F (x i))*f x) := by
  simp [payoff,signed,prod_mul_distrib,mul_assoc]

theorem signed_bounded (hp : law p) (hF : ∀ x,F x*F x = 1) (hf : ∀ x,|f x| ≤ 1) :
    |payoff (signed p F) f| ≤ 1 := by
  have he (x : Word X n) : |(∏ i,F (x i))*f x| ≤ 1 := by
    have hu : ∀ x,|F x| = 1 := fun x => by
      rw [← Real.sqrt_sq_eq_abs,sq,hF,Real.sqrt_one]
    simpa [abs_mul,Finset.abs_prod,hu] using hf x
  rw [payoff_signed,abs_le]
  exact ⟨le_payoff hp fun x => (abs_le.mp (he x)).1,payoff_le hp fun x => (abs_le.mp (he x)).2⟩

def trials (enc : X → Cube A) (τ : Vec X) : Traces :=
  fun n t => {b | ∃ f,Transition enc n t f ∧ b ≤ (payoff τ f)^2}

def live (enc : X → Cube A) (τ : Vec X) (t : ℕ) :=
  ∃ f,Transition enc 1 t f ∧ 0 < (payoff τ f)^2

theorem trials_bound (hp : law p) (hF : ∀ x,F x*F x = 1) {b : ℝ}
    (h : b ∈ trials enc (signed p F) n t) : b ≤ 1 := by
  obtain ⟨f,hf,he⟩ := h
  have hb := signed_bounded hp hF hf.bounded
  exact he.trans (by rw [← sq_abs];exact pow_le_one₀ (abs_nonneg _) hb)

theorem trials_mul {m q : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ∈ trials enc τ n t) (k : b ∈ trials enc τ m q) :
    a*b ∈ trials enc τ (n+m) (t+q) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hc⟩ := k
  exact ⟨_,hf.concat hg,by rw [payoff_product,mul_pow];exact mul_le_mul he hc hb (ha.trans he)⟩

theorem trials_pad {q : ℕ} {b : ℝ} (h : b ∈ trials enc τ n t) (k : t ≤ q) :
    b ∈ trials enc τ n q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨_,hf.pad k,he⟩

theorem trials_regular (hp : law p) (hF : ∀ x,F x*F x = 1) (ht : t ≤ r)
    (h : live enc (signed p F) t) : Regular (atRate (trials enc (signed p F)) r) where
  bounded := fun hb => trials_bound hp hF hb
  base := by
    obtain ⟨f,hf,he⟩ := h
    refine ⟨_,he,fun n => ?_⟩
    have hpow (m : ℕ) : ((payoff (signed p F) f)^2)^m ∈ trials enc (signed p F) m (m*t) := by
      induction m with
      | zero =>
        refine ⟨fun _ => 1,⟨Unit,inferInstance,_,fun _ => 1,
          (Pure.start (fun _ => 1) (by simp [dot])).pad (Nat.zero_le _),by simp [dot],by simp [dot]⟩,?_⟩
        simp [payoff]
      | succ m ih =>
        rw [pow_succ _ m,Nat.succ_mul]
        exact trials_mul (by positivity) he.le ih ⟨_,hf,le_rfl⟩
    exact trials_pad (hpow n) (Nat.le_floor (by rw [Nat.cast_mul,mul_comm];gcongr))
  down := by
    rintro n a b hab ⟨f,hf,hb⟩
    exact ⟨f,hf,hab.trans hb⟩
  product := by
    intro m n a b ha hb he hk
    have hr : 0 ≤ r := le_trans (Nat.cast_nonneg _) ht
    apply trials_pad (trials_mul ha hb he hk)
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_add,mul_add]
    exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

theorem tilted_trials (hp : law p) (hF : ∀ x,F x*F x = 1) (ht : t < r)
    (h : live enc (signed p F) t) :
    ∃ b : ℝ,0 < b ∧ b ≤ 1 ∧ ∀ n : ℕ,0 < n → ∀ j f,Transition enc n j f →
      (b^2)^j * (payoff (signed p F) f)^2 ≤
        ((b^2)^r * rate (atRate (trials enc (signed p F)) r))^n := by
  have hh := trials_regular hp hF ht.le h
  have dd : Diagram (diagram (trials enc (signed p F)) r
      (rate (atRate (trials enc (signed p F)) r))) := by
    constructor
    · rintro _ _ _ _ ⟨m,s,u,hm,hu,hp1,rfl,rfl⟩ ⟨n,k,v,hn,hv,hp2,rfl,rfl⟩
      exact ⟨m+n,s+k,_,by omega,trials_mul hp1.le hp2.le hu hv,mul_pos hp1 hp2,by push_cast;ring,
        by rw [Real.log_mul hp1.ne' hp2.ne',Nat.cast_add];ring⟩
    · obtain ⟨f,hf,he⟩ := h
      exact ⟨_,_,⟨1,t,_,by decide,⟨f,hf,le_rfl⟩,he,rfl,rfl⟩,by simpa using sub_neg.mpr ht⟩
    rintro _ _ ⟨n,j,u,hn,hf,hp',rfl,rfl⟩ he
    have hu := hh.exponential hn (trials_pad hf (Nat.le_floor (sub_nonpos.mp he))) hp'.le
    rw [sub_nonpos,← Real.log_pow]
    exact Real.log_le_log hp' hu
  obtain ⟨b,hb,hb',he⟩ := tilted hh.positive dd
  exact ⟨b,hb,hb',fun n hn j f hf => he n hn j _ ⟨f,hf,le_rfl⟩⟩

end DirectProduct
