module

public import Proofs.DigitAt
public import Proofs.Tests

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ} [hp : Fact p.Prime]

def GoodChar (p q : ℕ) : Prop := q = 0 ∨ q.Prime ∧ q ≠ p

/-- Conditions (2), (3), (3), tested at depth k. -/
def Accepts (w u v : ℤ_[p]) (q k : ℕ) : Prop :=
  digitAt w k = 1 ∧ q ∣ p^k - residue u k ∧ q ∣ p^k - residue v k

def Program (s : ℕ) (L : ℕ → Finset ℕ) (m : ℕ → ℕ) (w u v : ℤ_[p]) : Prop :=
  Fast m ∧ s < m 0 ∧ residue w 1 = 1 ∧ residue u 1 = 1 ∧ residue v 1 = 1 ∧
  ∀ (q k : ℕ), GoodChar p q → 0 < k → (Accepts w u v q k ↔ ∃ i, m i = k ∧ q ∈ L i)

theorem realize_schedule (s : ℕ) (L : ℕ → Finset ℕ)
    (hL : ∀ i, ∀ q ∈ L i, q.Prime ∧ q ≠ p) :
    ∃ (m : ℕ → ℕ) (w u v : ℤ_[p]), Program s L m w u v := by
  obtain ⟨f,hzero,hu0,hv0,ht⟩ := stages hp.out L hL s
  have ha : StrictMono (fun i => (f i).a) :=
    strictMono_nat_of_lt_succ fun i => (ht i).2.1
  obtain ⟨u,hu⟩ := lift_steps (p := p) ha (fun i => (f i).u) (fun i => (ht i).2.2.1)
  obtain ⟨v,hv⟩ := lift_steps (p := p) ha (fun i => (f i).v) (fun i => (ht i).2.2.2.1)
  have he (x : ℤ_[p]) (z : ℕ → ℕ) (e : ∀ i, PadicInt.toZModPow (f i).a x = z i)
      (hz : z 0 = 1) : residue x 1 = 1 := by
    rw [← residue_mod x (f 0).pos, residue, e, hz, ZMod.val_natCast_of_lt
      (Nat.one_lt_pow (f 0).pos.ne' hp.out.one_lt),pow_one,Nat.mod_eq_of_lt hp.out.one_lt]
  let m := fun i => (f (i+1)).a
  have hm : Fast m := by
    intro i
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : i+2 ≤ i+1+2)) (ht (i+1)).1
  obtain ⟨w,hw,hwm⟩ := marks (p := p) m
  refine ⟨m,w,u,v,hm, ?_, hw, he u _ hu hu0, he v _ hv hv0, ?_⟩
  · have h := (ht 0).2.1
    unfold m
    omega
  · intro q k hq hk
    have hc (i : ℕ) :
        (q ∣ p^m i - residue u (m i) ∧ q ∣ p^m i - residue v (m i)) ↔ q ∈ L i := by
      obtain ⟨_,_,_,_,_,hx,_,hy,e⟩ := ht i
      rcases hq with rfl|⟨hq,_⟩
      · have hn : 0 ∉ L i := fun h => (hL _ _ h).1.ne_zero rfl
        simp [hn, Nat.sub_ne_zero_of_lt (residue_lt u (m i))]
      · unfold m residue
        rw [hu,hv,ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy]
        exact e q hq
    rw [Accepts, hwm k hk]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,rfl,(hc i).mp h⟩
    · rintro ⟨i,rfl,h⟩
      exact ⟨⟨i,rfl⟩,(hc i).mpr h⟩

end PadicBetti
