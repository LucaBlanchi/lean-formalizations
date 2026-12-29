module

public import Proofs.Base

@[expose] public noncomputable section

open Polynomial Finset
namespace PolyPowers

variable {D : ℕ}

def wt (D : ℕ) (p : ℤ[X]) (i : Fin D) := p.coeff i.val

def avg {I : Type} [Fintype I] (w : I → ℤ) (f : I → ℤ) := ∑ i, w i * f i

def total {I : Type} [Fintype I] (w : I → ℤ) := ∑ i, w i

lemma mass {p : ℤ[X]} (hp : Pos p) (e : p.coeff 0 = 1) (d : 0 < D) : 0 < total (wt D p) := by
  refine sum_pos' (fun i _ => hp _) ⟨⟨0,d⟩,mem_univ _,?_⟩
  change 0 < p.coeff 0
  rw [e]; norm_num

def test (q : ℤ[X]) (k : ℕ) (C : ℤ) (x : ℤ) : ℤ :=
  if x < 0 then C else if x ≤ k then q.coeff (k-x.toNat) else 0

lemma shift {p : ℤ[X]} (q : ℤ[X]) (k : ℕ) (C : ℤ) (d : p.natDegree < D)
    {r : ℤ} (h : 0 ≤ r) :
    avg (wt D p) (fun i => test q k C (i.val+r)) =
      if r ≤ k then (p*q).coeff (k-r.toNat) else 0 := by
  unfold avg wt test
  split_ifs with e
  · rw [convolve _ _ d]
    apply sum_congr rfl
    intro i _
    dsimp only
    split_ifs <;> try omega
    · rw [show k - ((i.val : ℤ)+r).toNat = k-r.toNat-i.val by omega]
  apply sum_eq_zero
  intro i _
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]

/-- Force every translate, including a shift crossing the left endpoint.
The zero coefficient contributes the full penalty for any such shift. -/
lemma positive_shift {p : ℤ[X]} (hp : Pos p) (e : p.coeff 0 = 1)
    (q : ℤ[X]) (k : ℕ) (c : ∀ i ≤ k, 0 ≤ (p*q).coeff i)
    (d : p.natDegree < D) :
    ∃ C : ℤ, ∀ r : ℤ, 0 ≤ avg (wt D p) (fun i => test q k C (i.val+r)) := by
  have hd : 0 < D := by omega
  let M := ∑ i ∈ range (k+1), |q.coeff i|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  let C := M * total (wt D p)
  have hc : 0 ≤ C := mul_nonneg hm (mass hp e hd).le
  refine ⟨C,fun r => ?_⟩
  by_cases hr : 0 ≤ r
  · rw [shift _ _ _ d hr]
    split <;> first | exact c _ (Nat.sub_le ..) | exact le_rfl
  let u := fun i : Fin D => test q k C (i.val + r)
  have hu (i : Fin D) : 0 ≤ u i + M := by
    unfold u test
    split_ifs
    · exact add_nonneg hc hm
    · have h : |q.coeff (k - ((i.val : ℤ)+r).toNat)| ≤ M :=
        single_le_sum (f := fun i => |q.coeff i|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr (by omega))
      linarith [(abs_le.mp h).1]
    exact add_nonneg le_rfl hm
  let z : Fin D := ⟨0,hd⟩
  have h := single_le_sum (f := fun i => wt D p i * (u i + M))
    (fun i _ => mul_nonneg (hp i.val) (hu i)) (mem_univ z)
  have uz : u z = C := by simp [z,u,test,lt_of_not_ge hr]
  have xz : wt D p z = 1 := e
  rw [xz,uz,one_mul] at h
  simp only [mul_add,sum_add_distrib,← sum_mul] at h
  change C + M ≤ avg (wt D p) u + total (wt D p) * M at h
  change 0 ≤ avg (wt D p) u
  unfold C at h; linarith

/-- An integral centred test for each generator, with uniform mean at least
one on every translate of that generator's coefficient law. -/
lemma centred {p : ℤ[X]} (h : p.coeff 0 = 1) (lin : 0 < p.coeff 1)
    {a b : ℕ} (e : a ≠ b) (bad : a < b → ¬Pos (p^(b-a)))
    (pa : Pos (p^a)) (pb : Pos (p^b))
    (da : (p^a).natDegree < D) (db : (p^b).natDegree < D) :
    ∃ f : ℤ → ℤ, avg (wt D (p^b)) (fun i => f i.val) = 0 ∧
      ∀ r : ℤ, total (wt D (p^a)) ≤ avg (wt D (p^a)) (fun i => f (i.val+r)) := by
  obtain ⟨q,k,c,g⟩ := separate h lin e bad
  obtain ⟨C,u⟩ := positive_shift pa (unit_pow h _) q k c da
  let t := test q k C
  have z : avg (wt D (p^b)) (fun i => t i.val) < 0 := by
    simpa [t,g] using (shift q k C db (r := 0) le_rfl).trans_lt (by simp [g])
  let B := total (wt D (p^b))
  let v := avg (wt D (p^b)) (fun i => t i.val)
  have bp : 0 < B := mass pb (unit_pow h _) (by omega)
  have formula (w : Fin D → ℤ) (f : Fin D → ℤ) :
      avg w (fun i => B*f i-v) = B*avg w f - v*total w := by
    simp only [avg,total,Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro _ _; ring
  refine ⟨fun x => B * t x - v,?_,?_⟩
  · rw [formula (wt D (p^b)) (fun i => t i.val)]
    unfold v B; ring
  intro r
  rw [formula (wt D (p^a)) (fun i => t (i.val+r))]
  have l : v ≤ -1 := by unfold v; omega
  have nn : 0 ≤ avg (wt D (p^a)) (fun i => t (i.val+r)) := u r
  linarith [mul_nonneg bp.le nn,mul_le_mul_of_nonneg_right l (mass pa (unit_pow h _) (D := D) (by omega)).le]

end PolyPowers
