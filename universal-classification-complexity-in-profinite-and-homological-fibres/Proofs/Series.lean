module

public import Proofs.Residues
public import Proofs.ScaleArithmetic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {N k : ℕ}

def Round (A : Type) [CommGroup A] (N m n : ℕ) :=
  m ∣ n ∧ ∃ k : ℕ, k ≠ 0 ∧ N ∣ k ∧ (∀ a : A, a^(2^k) * a⁻¹ ∈ powers A m) ∧
    ∀ i : ℕ, i < 4 → m*((2^k)^(i+1)-1) ∣ n

def Series (A : Type) [CommGroup A] (N : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,m,n => m ∣ n
  | k+1,m,n => ∃ a : ℕ, Round A N m a ∧ Series A N k a n

lemma Series.dvd (h : Series A N k m n) : m ∣ n := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,hr,hs⟩ := h
    exact hr.1.trans (ih hs)

variable [IsMulTorsionFree A] (h : Localized j)
include h
lemma round_exists (hN : N ≠ 0) (hm : m ≠ 0) : ∃ n, n ≠ 0 ∧ Round A N m n := by
  have := finite_mod h hm
  let X := A ⧸ powers A m
  let p := QuotientGroup.mk' (powers A m)
  have hi := inj_mod (m:=m) h (k:=2) (by decide)
  let d : MulAut X := MulEquiv.ofBijective (powMonoidHom 2)
    ⟨hi,Finite.surjective_of_injective hi⟩
  let k := N * Nat.card (MulAut X)
  have hk : k ≠ 0 := mul_ne_zero hN Nat.card_pos.ne'
  have he : d^k = 1 := by unfold k; rw [Nat.mul_comm,pow_mul,pow_card_eq_one',one_pow]
  let f (i : ℕ) := (2^k)^(i+1)-1
  let v := ∏ i ∈ Finset.range 4, f i
  have hv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀ (one_lt_pow₀ (by decide) hk) (Nat.succ_ne_zero i)))
  refine ⟨m*v,mul_ne_zero hm hv,dvd_mul_right _ _,k,hk,dvd_mul_right _ _,?_,?_⟩
  · intro a
    apply (QuotientGroup.eq_one_iff _).mp
    change p _ = 1
    rw [map_mul,map_inv,map_pow,← pow_apply (b:=d) (m:=2) (fun _ => rfl),he]
    simp
  intro i hi
  exact Nat.mul_dvd_mul_left m (Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi))

lemma series_exists (hN : N ≠ 0) (k : ℕ) (hm : m ≠ 0) :
    ∃ n, n ≠ 0 ∧ Series A N k m n := by
  induction k generalizing m with
  | zero => exact ⟨m,hm,dvd_refl _⟩
  | succ k ih =>
    obtain ⟨a,ha,hr⟩ := round_exists h hN hm
    obtain ⟨b,hb,hs⟩ := ih ha
    exact ⟨b,hb,a,hr,hs⟩

end ProfiniteFibres.Ordinary
