module

public import Proofs.Amplify

@[expose] public noncomputable section

open Finset Polynomial
namespace PolyPowers

variable {n D M : ℕ}

def code (M : ℕ) (x : Fin n → Fin D) : ℕ := ∑ i, M^i.val*(x i).val

lemma code_succ (x : Fin (n+1) → Fin D) :
    code M x = (x 0).val + M * code M (fun i : Fin n => x i.succ) := by
  unfold code
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ',mul_assoc]

lemma code_inj (d : D ≤ M) (pm : 0 < M) :
    Function.Injective (code (n := n) (D := D) M) := by
  induction n with
  | zero => intro f g _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g e
    rw [code_succ,code_succ] at e
    have le (x : Fin (n+1) → Fin D) := (x 0).isLt.trans_le d
    have h := congrArg (· % M) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (le f),
      Nat.mod_eq_of_lt (le g)] at h
    rw [h] at e
    have t := ih (Nat.eq_of_mul_eq_mul_left pm (Nat.add_left_cancel e))
    funext i
    refine Fin.cases (Fin.ext h) ?_ i
    exact fun j => congrFun t j

lemma code_change {d : ℕ} (u x : Fin n → Fin D) (v r : Fin n → Fin d)
    (e : ∀ i, (x i).val + (r i).val = (u i).val + (v i).val) :
    code M x + code M r = code M u + code M v := by
  unfold code
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,← mul_add,e]

def block {I : Type} [Fintype I] (index : I → ℕ) (f : I → ℤ) : ℤ[X] :=
  ∑ i, C (f i)*X^(index i)

lemma block_coeff {I : Type} [Fintype I] {index : I → ℕ}
    (inj : Function.Injective index) (f : I → ℤ) (i : I) : (block index f).coeff (index i) = f i := by
  classical
  simp [block,inj.eq_iff]

lemma block_neg {I : Type} [Fintype I] {index : I → ℕ} {f : I → ℤ}
    (inj : Function.Injective index) {m : ℕ} (neg : (block index f).coeff m < 0) :
    ∃ i, m = index i ∧ f i < 0 := by
  by_cases e : ∃ i, m = index i
  · obtain ⟨i,rfl⟩ := e
    rw [block_coeff inj] at neg
    exact ⟨i,rfl,neg⟩
  push Not at e
  simp [block,e] at neg

lemma block_mul {I : Type} [Fintype I] (index : I → ℕ) (f : I → ℤ) (p : ℤ[X]) (k : ℕ) :
    (block index f * p).coeff k =
    avg f (fun i => if index i ≤ k then p.coeff (k-index i) else 0) := by
  simp only [block,avg,sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

lemma block_form {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (ex : J → I → ℕ) (u : I → ℤ) :
    ∏ j, block (ex j) u = block (fun x : J → I => ∑ j, ex j (x j)) (fun x => ∏ j, u (x j)) := by
  unfold block
  rw [Fintype.prod_sum (fun j i => C (u i) * X^ex j i)]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← map_prod,← Finset.prod_pow_eq_pow_sum]

def tensor (n M : ℕ) (p : ℤ[X]) := ∏ i : Fin n, expand ℤ (M^i.val) p

lemma decomp (p : ℤ[X]) (d : p.natDegree < D) : p = block (fun i : Fin D => i.val) (wt D p) :=
  (p.as_sum_range_C_mul_X_pow' d).trans (Fin.sum_univ_eq_sum_range
    (fun i => C (p.coeff i) * X^i) D).symm

lemma tensor_pow (p : ℤ[X]) (k : ℕ) (d : (p^k).natDegree < D) :
    tensor n M p ^ k = block (code M) (product n (wt D (p^k))) := by
  have one (i : Fin n) : (expand ℤ (M^i.val) p)^k =
      block (fun z : Fin D => M^i.val*z.val) (wt D (p^k)) := by
    rw [← map_pow]
    conv_lhs => rw [decomp _ d]
    simp [block,map_sum,expand_X,pow_mul]
  rw [tensor,← prod_pow,prod_congr rfl (fun i _ => one i)]
  exact block_form (fun (j : Fin n) (z : Fin D) => M^j.val*z.val) _

lemma tensor_pos {p : ℤ[X]} (k : ℕ) (d : (p^k).natDegree < D)
    (h : Pos (p^k)) : Pos (tensor n M p ^ k) := by
  intro i
  rw [tensor_pow _ _ d,block,finsetSum_coeff]
  apply sum_nonneg
  intro u _
  rw [coeff_C_mul_X_pow]
  split
  · exact product_nonneg (fun z : Fin D => h z.val) _
  exact le_rfl

lemma tensor_read {p : ℤ[X]} (k : ℕ) (d : (p^k).natDegree < D) (pm : 0 < M)
    (hd : D ≤ M) (hn : 0 < n) (e : p.coeff 0 = 1) (i : ℕ) (hi : i < D) :
    (tensor n M p ^ k).coeff i = (p^k).coeff i := by
  let z : Fin n := ⟨0,hn⟩
  let x (j : Fin n) : Fin D := if j = z then ⟨i,hi⟩ else ⟨0,by omega⟩
  have hc : code M x = i := by
    rw [code,sum_eq_single z]
    · simp [x,z]
    · intro b _ h; simp [x,h]
    simp
  rw [tensor_pow _ _ d]
  conv_lhs => rw [← hc]
  rw [block_coeff (code_inj hd pm),product,prod_eq_single z]
  · simp [wt,x]
  · intro j _ h; simp [wt,x,h,unit_pow e]
  simp

end PolyPowers
