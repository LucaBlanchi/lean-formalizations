module

public import Proofs.Inverse

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p : ℕ} [hp : Fact p.Prime] {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Test the j-th digit, optionally adding the two characteristic tests. -/
def comparisons (a P L : Module.End K V) (x : V) (d w u v j : ℕ) (c : Bool) : Prop :=
  (S a P L w ^ d) ((S a P L 0 ^ (d*j)) x) = (S a P L 1 ^ (d*(j+1))) x ∧
  (c=true →
    R a P L u (S a P L 0 x) = R a P L 0 (S a P L u x) ∧
    R a P L v (S a P L 0 x) = R a P L 0 (S a P L v x))

/-- Admissible inputs after the cutoff and projection of §3.1.
Here D=1, s=2 and N=p^M. -/
def system (M : ℕ) (w u v : ℤ_[p]) (j : ℕ) (c : Bool) (a P : Module.End K V) :
    Submodule K V where
  carrier := {x | P x=x ∧ (∑ i ∈ range (p^M), (a^(p^4))^i) x=0 ∧
    comparisons a P (invOn (p^M) a) x p (residue w M) (residue u M) (residue v M) j c}
  zero_mem' := by simp [comparisons]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred,comparisons] at hx hy ⊢
    refine ⟨by rw [map_add,hx.1,hy.1],by rw [map_add,hx.2.1,hy.2.1,add_zero],
      by simp only [map_add,hx.2.2.1,hy.2.2.1], fun h => ?_⟩
    simp only [map_add,(hx.2.2.2 h).1,(hy.2.2.2 h).1,(hx.2.2.2 h).2,(hy.2.2.2 h).2,and_self]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred,comparisons] at hx ⊢
    refine ⟨by rw [map_smul,hx.1],by rw [map_smul,hx.2.1,smul_zero],
      by simp only [map_smul,hx.2.2.1],fun h => ?_⟩
    simp only [map_smul,(hx.2.2.2 h).1,(hx.2.2.2 h).2,and_self]

def success (w u v : ℤ_[p]) (j : ℕ) (c : Bool) (q k : ℕ) :=
  digitAt w k = j ∧ (c=true → q ∣ p^k - residue u k ∧ q ∣ p^k - residue v k)

variable {M n : ℕ} {ζ : K} {w u v : ℤ_[p]}

theorem cutoff [NeZero ((p^M : ℕ) : K)] (hζ : IsPrimitiveRoot ζ (p^n)) (hn : n ≤ M)
    (x : Fibre (p^M) K) (hx : x ≠ 0) :
    (∑ i ∈ range (p^M), (lamp (p^M) p ζ ^ (p^4))^i) x=0 ↔ 4 < n := by
  have he (j : ZMod (p^M)) :
      (∑ i ∈ range (p^M), (lamp (p^M) p ζ ^ (p^4))^i) x j =
        (∑ i ∈ range (p^M), ((ζ^(1+p^2*j.val))^(p^4))^i) * x j := by
    simp only [LinearMap.sum_apply,Finset.sum_apply,← pow_mul,lamp_pow,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (p^4*i),mul_assoc]
  constructor
  · intro h
    by_contra! hle
    apply hx
    ext j
    have e := he j
    have e' := ((lamp_order hζ j.val).pow_eq_one_iff_dvd (p^4)).mpr
      (pow_dvd_pow p hle)
    rw [h,e'] at e
    simp only [Pi.zero_apply,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (NeZero.ne _)
  · intro h
    ext j
    rw [he]
    have hζ' := lamp_order hζ j.val
    have ht : (ζ^(1+p^2*j.val))^(p^4) ≠ 1 := by
      rw [Ne,hζ'.pow_eq_one_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.out.pos) (pow_lt_pow_right₀ hp.out.one_lt h)
    have h0 := mul_geom_sum ((ζ^(1+p^2*j.val))^(p^4)) (p^M)
    rw [← pow_mul _ (p^4) (p^M),(hζ'.pow_eq_one_iff_dvd _).mpr
      (dvd_mul_of_dvd_right (pow_dvd_pow p hn) _), sub_self] at h0
    rw [(mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht),zero_mul]
    rfl

theorem lamp_reduce (hζ : IsPrimitiveRoot ζ (p^n)) (hn : n ≤ M) (x : ℤ_[p]) :
    lamp (p^M) p ζ ^ residue x M = lamp (p^M) p ζ ^ residue x n := by
  apply LinearMap.ext
  intro y
  funext j
  rw [lamp_pow,lamp_pow]
  congr 1
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  apply Nat.ModEq.mul_right
  rw [Nat.ModEq,residue_mod x hn,Nat.mod_eq_of_lt (residue_lt _ _)]

theorem system_on_fibre [NeZero ((p^M : ℕ) : K)] (q : ℕ) [CharP K q]
    (j : ℕ) (hj : j < p) (c : Bool)
    (hw : residue w 1 = 1) (hu : residue u 1 = 1) (hv : residue v 1 = 1)
    (hζ : IsPrimitiveRoot ζ (p^n)) (hn : n ≤ M) (x : Fibre (p^M) K) :
    x ∈ system M w u v j c (lamp _ p ζ) (average _ K) ↔
      (∀ j, x j = x 0) ∧ (x ≠ 0 → 4 < n ∧ success w u v j c q (n-2)) := by
  by_cases hx : x = 0
  · subst x; simp
  have hz : average (p^M) K x = x ↔ ∀ j, x j = x 0 := by
    constructor
    · intro h j; rw [← h]; rfl
    · intro h
      rw [show x = (fun _ => x 0) from funext h,average_const]
  change average _ K x = x ∧ _ ∧ _ ↔ _
  rw [cutoff hζ hn x hx,← hz,imp_iff_right hx]
  refine and_congr_right (fun h => and_congr_right fun hl => ?_)
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have hvζ : IsPrimitiveRoot ζ (p^2*p^k) := by rwa [mul_comm,← pow_add]
  have hr := lamp_relations hvζ (pow_dvd_pow p (show k ≤ M by omega))
  have hη : IsPrimitiveRoot (ζ^(p^k)) (p^2) := by
    simpa only [Nat.mul_div_cancel _ (Nat.pow_pos hp.out.pos)] using
      hvζ.pow_of_dvd (show p^k ≠ 0 from (Nat.pow_pos hp.out.pos).ne') (dvd_mul_left _ _)
  have hf {r : ℤ_[p]} (hrr : residue r 1=1) := evaluate_one q (by omega : 0 < k) (by decide : 0 < 2) hη hr
    (lamp_inverse (by omega) hζ (pow_dvd_pow p hn)) h hx hrr
  have he := (hf hw j hj).1
  have eu := (hf hu 0 hp.out.pos).2
  have ev := (hf hv 0 hp.out.pos).2
  simp only [show 2-1=1 by decide,pow_one,comparisons,success,S,R,pow_succ _ (residue _ _),
    lamp_reduce hζ hn,Nat.add_sub_cancel] at he eu ev ⊢
  exact and_congr he (imp_congr_right (fun _ => and_congr eu ev))

end PadicBetti.Affine
