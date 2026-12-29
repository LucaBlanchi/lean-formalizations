module

public import Proofs.Program

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ} [hp : Fact p.Prime] {k s q : ℕ}
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Three comparisons on one input. The exponents w,u,v have been reduced
modulo p^(k+s). Here d = p^(s−1). -/
def OperatorTests (a P L : Module.End K V) (x : V) (d w u v : ℕ) : Prop :=
  (S a P L w ^ d) ((S a P L 0 ^ d) x) = (S a P L 1 ^ (d*2)) x ∧
  R a P L u (S a P L 0 x) = R a P L 0 (S a P L u x) ∧
  R a P L v (S a P L 0 x) = R a P L 0 (S a P L v x)

variable {h a P L : Module.End K V} {η : K} {x : V}

omit hp in
theorem order_digit (hs : 0 < s) (hη : IsPrimitiveRoot η (p^s)) :
    IsPrimitiveRoot η (p * p^(s-1)) := by
  rwa [← pow_succ',Nat.sub_add_cancel hs]

theorem evaluate_one (q : ℕ) [CharP K q] (hk : 0 < k) (hs : 0 < s)
    (hη : IsPrimitiveRoot η (p^s))
    (d : Relations (p^k) η h a P) (hL : (a-1)*L=1) (hx : P x = x) (hn : x ≠ 0)
    {w : ℤ_[p]} (hw : residue w 1 = 1) (j : ℕ) (hj : j < p) :
    ((S a P L (residue w (k+s)) ^ (p^(s-1))) ((S a P L 0 ^ (p^(s-1)*j)) x) =
      (S a P L 1 ^ (p^(s-1)*(j+1))) x ↔ digitAt w k = j) ∧
    (R a P L (residue w (k+s)) (S a P L 0 x) = R a P L 0 (S a P L (residue w (k+s)) x) ↔
      q ∣ p^k - residue w k) := by
  have hw' := residue_pos hw hk
  have eq := on_character q hp.out.one_lt (Nat.pow_pos hp.out.pos)
    (order_digit hs hη) d hL hx hn (residue w (k+s) / p^k) j hw' (residue_lt w k)
  rw [← residue_split w (show k ≤ k+s by omega), Nat.ModEq,
    quotient_digit w (show k < k+s by omega),Nat.mod_eq_of_lt hj] at eq
  exact eq

theorem evaluate_all (q : ℕ) [CharP K q] (hk : 0 < k) (hs : 0 < s)
    (hη : IsPrimitiveRoot η (p^s))
    (d : Relations (p^k) η h a P) (hL : (a-1)*L=1) (hx : P x = x) (hn : x ≠ 0)
    {w u v : ℤ_[p]} (hw : residue w 1 = 1) (hu : residue u 1 = 1) (hv : residue v 1 = 1) :
    OperatorTests a P L x (p^(s-1)) (residue w (k+s)) (residue u (k+s)) (residue v (k+s))
      ↔ Accepts w u v q k := by
  have e := (evaluate_one q hk hs hη d hL hx hn hw 1 hp.out.one_lt).1
  rw [Nat.mul_one] at e
  exact and_congr e (and_congr (evaluate_one q hk hs hη d hL hx hn hu 0 hp.out.pos).2
    (evaluate_one q hk hs hη d hL hx hn hv 0 hp.out.pos).2)

end PadicBetti
