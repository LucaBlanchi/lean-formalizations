module

public import Matrices.DivisorBound
public import Matrices.SylvesterPolynomial
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

abbrev ShiftCoord (k l : ℕ) :=
  (Fin k × Fin k) ⊕ {a : Fin l × Fin l // ¬(a.1.val = 0 ∧ a.2.val = 0)} ⊕ (Fin k × Fin l)

abbrev shiftDim (k l : ℕ) := Fintype.card (ShiftCoord k l)

variable {k l : ℕ}

theorem shiftDim_eq (k l : ℕ) (hl : 0 < l) :
    shiftDim k l = k*k + (l*l-1 + k*l) := by
  let z : Fin l := ⟨0,hl⟩
  have hh : (fun a : Fin l × Fin l => ¬(a.1.val = 0 ∧ a.2.val = 0)) = (· ≠ (z,z)) := by
    funext a
    simp [z,Prod.ext_iff,Fin.ext_iff]
  unfold shiftDim ShiftCoord
  have hcard : Fintype.card {a : Fin l × Fin l // ¬(a.1.val = 0 ∧ a.2.val = 0)} =
      Fintype.card {a : Fin l × Fin l // a ≠ (z,z)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun a => Iff.of_eq (congrFun hh a)))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
  simp [Fintype.card_subtype_compl]

def shiftB {R : Type*} (x : Fin (shiftDim k l) → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => x (Fintype.equivFin (ShiftCoord k l) (.inl (i,j)))

def shiftD {R : Type*} [Zero R] (x : Fin (shiftDim k l) → R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j => if h : ¬(i.val=0 ∧ j.val=0) then
    x (Fintype.equivFin (ShiftCoord k l) (.inr (.inl ⟨(i,j),h⟩))) else 0

def shiftZ {R : Type*} (x : Fin (shiftDim k l) → R) : Matrix (Fin k) (Fin l) R :=
  Matrix.of fun i j => x (Fintype.equivFin (ShiftCoord k l) (.inr (.inr (i,j))))

def shiftEncode {R : Type*} (B : Matrix (Fin k) (Fin k) R) (D : Matrix (Fin l) (Fin l) R)
    (Z : Matrix (Fin k) (Fin l) R) (a : Fin (shiftDim k l)) :=
  Sum.elim (fun p => B p.1 p.2)
    (Sum.elim (fun p => D p.val.1 p.val.2) (fun p => Z p.1 p.2))
    ((Fintype.equivFin (ShiftCoord k l)).symm a)

theorem shiftEncode_recover {R : Type*} [Zero R] (B : Matrix (Fin k) (Fin k) R)
    (D : Matrix (Fin l) (Fin l) R) (Z : Matrix (Fin k) (Fin l) R)
    (hd : ∀ i, i.val = 0 → D i i = 0) :
    shiftB (shiftEncode B D Z) = B ∧ shiftD (shiftEncode B D Z) = D ∧
      shiftZ (shiftEncode B D Z) = Z := by
  refine ⟨?_,?_,?_⟩
  · ext i j; simp [shiftB,shiftEncode]
  · ext i j
    by_cases h : ¬(i.val=0 ∧ j.val=0)
    · simp [shiftD,shiftEncode,h]
    replace h := not_not.mp h
    obtain rfl := Fin.ext (h.1.trans h.2.symm)
    simp [shiftD,h.1,hd i h.1]
  · ext i j; simp [shiftZ,shiftEncode]

def shiftResultant (k l : ℕ) : MvPolynomial (Fin (shiftDim k l)) ℤ :=
  sylvesterResultant (shiftB MvPolynomial.X) (shiftD MvPolynomial.X) (shiftZ MvPolynomial.X)

theorem shiftResultant_eval (x : Fin (shiftDim k l) → ℤ) :
    MvPolynomial.eval x (shiftResultant k l) =
      sylvesterResultant (shiftB x) (shiftD x) (shiftZ x) := by
  rw [shiftResultant,← sylvesterResultant_map]
  congr 1
  · ext i j; simp [shiftB]
  · ext i j
    simp only [Matrix.map_apply, shiftD, Matrix.of_apply]
    split <;> simp
  · ext i j; simp [shiftZ]

theorem shiftResultant_ne_zero (k l : ℕ) : shiftResultant k l ≠ 0 := by
  obtain ⟨B,D,Z,hd,h⟩ := sylvester_resultant_witness k l
  obtain ⟨hB,hD,hZ⟩ := shiftEncode_recover B D Z hd
  intro he
  have hh := shiftResultant_eval (shiftEncode B D Z)
  rw [hB,hD,hZ,he,map_zero] at hh
  exact h hh.symm

end
end Matrices

namespace Matrices
open MvPolynomial Finset

theorem poly_eval_natAbs {ι : Type*} (P : MvPolynomial ι ℤ) :
    ∃ c e : ℕ, ∀ {N : ℕ}, 0 < N → ∀ x : ι → ℤ, (∀ i, (x i).natAbs ≤ N) →
      (eval x P).natAbs ≤ c * N ^ e := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs,0,fun _ _ _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨c,e,hc⟩ := hp
    obtain ⟨d,f,hd⟩ := hq
    refine ⟨c+d,e+f,?_⟩
    intro N hn x hx
    rw [map_add,add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((hc hn x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))
      ((hd hn x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega)))))
  | mul_X P i hp =>
    obtain ⟨c,e,hc⟩ := hp
    refine ⟨c,e+1,?_⟩
    intro N hn x hx
    rw [map_mul,eval_X,Int.natAbs_mul,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul (hc hn x hx) (hx i)

theorem poly_divisor_box {ι : Type*} (P : MvPolynomial ι ℤ) (j : ℕ) (hj : 0 < j) :
    ∃ N₀ : ℕ, ∀ {K N : ℕ}, 0 < K → N₀ ≤ N → N ≤ K^j →
      ∀ x : ι → ℤ, (∀ i, (x i).natAbs ≤ N) → eval x P ≠ 0 →
        (eval x P).natAbs.divisors.card ≤ K := by
  obtain ⟨c,e,hc⟩ := poly_eval_natAbs P
  obtain ⟨C,hC⟩ := divisorBound (j*(e+1)) (by positivity)
  refine ⟨C*c+1,?_⟩
  intro K N hk hn hu x hx hne
  have hh := hC _ (Int.natAbs_pos.mpr hne)
  have he : (eval x P).natAbs.divisors.card ^ (j*(e+1)) ≤ K ^ (j*(e+1)) := by
    refine hh.trans ((Nat.mul_le_mul_left _ (hc (by omega) x hx)).trans ?_)
    rw [← mul_assoc,pow_mul,pow_succ']
    exact Nat.mul_le_mul ((show C*c ≤ N by omega).trans hu) (Nat.pow_le_pow_left hu _)
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by positivity : j*(e+1) ≠ 0)).not_ge he

theorem poly_zeros_box {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (hp : P ≠ 0)
    (S : Finset ℤ) (hs : 0 < S.card) :
    ((Fintype.piFinset fun _ : Fin n => S).filter fun x => eval x P = 0).card * S.card ≤
      P.totalDegree * S.card ^ n := by
  have h := schwartz_zippel_totalDegree hp S
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  exact_mod_cast hh

end Matrices

namespace Matrices
open Matrix Finset MvPolynomial

variable {k l : ℕ}

theorem sylvester_box_estimate (k l j : ℕ) (hm : 0 < k*l) (hj : 0 < j) :
    ∃ c N₀ : ℕ, ∀ {K N Q : ℕ}, 0 < K → N₀ ≤ N → K^2 ≤ N → N ≤ K^j →
      (K^2)^((k*l+1).choose 2) < Q →
      ∀ (S : Finset ℤ), S.card = N → (∀ a ∈ S, a.natAbs ≤ N) →
      ∀ (t : (Fin (shiftDim k l) → ℤ) → Finset ℤ) (a : ℤ),
      (∀ x ∈ Fintype.piFinset (fun _ => S), t x ⊆ Icc a (a+N)) →
      (∀ x ∈ Fintype.piFinset (fun _ => S), ∀ b ∈ t x,
        ∃ d : ℕ, 0 < d ∧
          d * Q ≤ (sylvesterMatrix (shiftB x) (shiftD x + b • (1 : Matrix (Fin l) (Fin l) ℤ))).det.natAbs ∧
          ∃ X : Matrix (Fin k) (Fin l) ℤ,
            X * (shiftD x + b • (1 : Matrix (Fin l) (Fin l) ℤ)) - shiftB x * X = d • shiftZ x) →
      (∑ x ∈ Fintype.piFinset (fun _ => S), (t x).card) * K ≤ c * N ^ (shiftDim k l + 1) := by
  classical
  let P := shiftResultant k l
  obtain ⟨N₀,h₀⟩ := poly_divisor_box P j hj
  refine ⟨2 * P.totalDegree + 2 * (k*l),N₀,?_⟩
  intro K N Q hK hN hk hn hQ S hS hS' t a ht ha
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hk
  let A := Fintype.piFinset (fun _ : Fin (shiftDim k l) => S)
  have hc : A.card = N ^ shiftDim k l := by simp [A,Fintype.card_piFinset,hS]
  let Z := A.filter (fun x => eval x P = 0)
  have hz : Z.card * N ≤ P.totalDegree * N ^ shiftDim k l := by
    simpa only [hS] using poly_zeros_box P (shiftResultant_ne_zero k l) S (hS.symm ▸ hp)
  have hbad (x) (hx : x ∈ A) : (t x).card ≤ 2*N := by
    have hh := card_le_card (ht x hx)
    rw [Int.card_Icc] at hh
    omega
  have hgood (x) (hx : x ∈ A) (he : eval x P ≠ 0) : (t x).card * K ≤ 2*N*(k*l) := by
    have hdiv := h₀ hK hN hn x (fun i => hS' _ (Fintype.mem_piFinset.mp hx i)) he
    unfold P at he hdiv
    rw [shiftResultant_eval] at he hdiv
    have hh := sylvester_interval_large_gcd a N (shiftB x) (shiftD x) (shiftZ x) hm hQ he
      (t x) (ht x hx) (ha x hx)
    have hdiv' : (N / (K^2+1)+1) * K^2 ≤ 2*N := by
      have hh' := Nat.div_mul_le_self N (K^2+1)
      rw [mul_add] at hh'
      rw [add_mul,one_mul]
      omega
    exact (Nat.mul_le_mul_right K (hh.trans (Nat.mul_le_mul_right _ hdiv))).trans
      (by convert Nat.mul_le_mul_right (k*l) hdiv' using 1; ring)
  have hparts : (∑ x ∈ A, (t x).card) * K ≤
      Z.card * (2*N*K) + A.card * (2*N*(k*l)) := by
    rw [← sum_filter_add_sum_filter_not A (fun x => eval x P = 0), add_mul,sum_mul,sum_mul]
    apply Nat.add_le_add
    · simpa [Z] using sum_le_sum (s := Z) (fun x hx =>
        Nat.mul_le_mul_right K (hbad x (mem_filter.mp hx).1))
    · have hhh := sum_le_sum (s := A.filter (fun x => ¬eval x P = 0)) (fun x hx =>
        hgood x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      rw [sum_const,smul_eq_mul] at hhh
      exact hhh.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  apply hparts.trans
  rw [hc,add_mul (2*P.totalDegree),pow_succ]
  apply Nat.add_le_add
  · have hKN : K ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans hk
    calc
      _ = 2 * (Z.card*N) * K := by ring
      _ ≤ 2 * (P.totalDegree * N ^ shiftDim k l) * N := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hKN
      _ = _ := by ring
  · exact le_of_eq (by ring)
end Matrices
