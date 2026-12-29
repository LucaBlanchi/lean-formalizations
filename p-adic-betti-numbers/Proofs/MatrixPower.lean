module

public import Proofs.MatrixTower
public import Mathlib.GroupTheory.PGroup

@[expose] public noncomputable section

namespace PadicBetti.Power.Congruence

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

abbrev Mat (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]

lemma tangent (A : Mat p) (x : ℤ_[p]) (n : ℕ) :
    ∃ B : Mat p, (1+x • A)^n = 1 + (x*n) • A + (x*x) • B := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B + (n:ℤ_[p]) • (A*A) + x • (B*A),?_⟩
    rw [pow_succ,hB]
    simp only [mul_add,mul_one,one_mul,add_mul,Nat.cast_succ,add_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add]
    rw [← mul_assoc x x (n:ℤ_[p]),← mul_assoc x x x]
    abel

lemma congruent (k : ℕ) (g : Two ℤ_[p]) : proj p k g = 1 ↔
    ∃ A : Mat p, g.val = 1 + (p:ℤ_[p])^k • A := by
  have E (i j : Fin 2) :
      (proj p k g).val i j = (1:Mat p).map (PadicInt.toZModPow k) i j ↔
      (p:ℤ_[p])^k ∣ g.val i j - (1:Mat p) i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      sub_eq_zero]; rfl
  have B : (1:Mat p).map (PadicInt.toZModPow k) = (1:Two (ZMod (p^k))).val := by
    exact map_one (PadicInt.toZModPow k).mapMatrix
  constructor
  · intro h
    choose A hA using fun i j => (E i j).mp (by rw [h,B])
    refine ⟨Matrix.of A,Matrix.ext fun i j => ?_⟩
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,← hA]
    abel
  · rintro ⟨A,h⟩
    apply SpecialLinearGroup.ext
    intro i j
    rw [← B]
    apply (E i j).mpr
    exact ⟨A i j,by rw [h,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; abel⟩

lemma advance {k : ℕ} {g : Two ℤ_[p]} {A : Mat p} (hk : 2 ≤ k)
    (h : g.val = 1 + (p:ℤ_[p])^k • A) :
    ∃ B : Mat p, (g^p).val = 1 + (p:ℤ_[p])^(k+1) • A + (p:ℤ_[p])^(k+2) • B := by
  obtain ⟨B,hB⟩ := tangent A ((p:ℤ_[p])^k) p
  refine ⟨(p:ℤ_[p])^(k-2) • B,?_⟩
  rw [SpecialLinearGroup.coe_pow,h,hB,pow_succ,smul_smul,← pow_add,← pow_add,
    show k+2+(k-2) = k+k from by omega]

lemma deep (g : P p) (k : ℕ) (hk : k ≤ 2) : proj p k g.val = 1 := by
  obtain ⟨x,hx⟩ := red_pair p k (red p k g)
  have he : proj p k (base p x) = proj p k g.val := congrArg Subtype.val hx
  rw [← he]
  clear he hx
  induction x using FreeGroup.induction_on with
  | one => simp
  | of b =>
    rw [base,free,FreeGroup.lift_apply_of,proj,u_map]
    have h : PadicInt.toZModPow k ((p:ℤ_[p])^2) = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
      exact pow_dvd_pow _ hk
    rw [h,u_zero]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy,one_mul]
  | inv_of b hb => rw [map_inv,map_inv,hb,inv_one]

end PadicBetti.Power.Congruence
