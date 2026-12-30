module

public import Proofs.CosetPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Accounting for the forbidden translates at each doubling, with a
uniform lower bound on every coset, including the least populated one. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Code
open Finset Real
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [DecidableEq A] {D C H : Finset (Finset A)}
    {δ p : ℝ} {j : ℕ}

theorem enough (hD : #D = 2^j) (hH : (#(Insert.insert ∅ H):ℝ) ≤ δ*N A)
    (hu : δ*2^j ≤ 1/2) (hd : 0 ≤ δ) :
    (N A:ℝ)*exp (-2*(δ*2^j)) ≤ #(misses D (Insert.insert ∅ H)) := by
  let x := δ*2^j
  have he : exp (-2*x) ≤ 1-x := by
    rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hx : x ≤ 1/2 := hu
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
    nlinarith [show 0 ≤ x by unfold x;positivity]
  have hn : (N A:ℝ) ≤ #(misses D (Insert.insert ∅ H)) + (#D:ℝ)*#(Insert.insert ∅ H) :=
    by exact_mod_cast many_shifts D (Insert.insert ∅ H)
  rw [hD,show ((2^j:ℕ):ℝ) = 2^j by push_cast;rfl] at hn
  apply (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ N A by positivity)).trans
  unfold x
  linarith [mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (2:ℝ)^j)]

theorem density_rec (h : ∅ ∉ H) (pc : p*N A = (#C:ℝ))
    (hH : (#(Insert.insert ∅ H):ℝ) ≤ δ*N A) (hd : 0 ≤ δ) (hu : δ*2^j ≤ 1) :
    ∃ D,Built D H j ∧ #D = 2^j ∧
      potential D C ≤ (N A:ℝ)*exp ((-9/16*p+j*δ)*2^j) := by
  induction j with
  | zero =>
    refine ⟨{∅}, ⟨by simp [lin],by simp,by simp [h],∅,by simp,by ext;simp [test,mask]⟩,
      by simp,?_⟩
    simpa using init_potential C pc
  | succ j ih =>
    rw [pow_succ] at hu
    obtain ⟨D,g,eq,hi⟩ := ih (by linarith)
    have h₀ := enough eq hH (by linarith) hd
    have hn : 0 < (N A:ℝ)*exp (-2*(δ*2^j)) := by positivity
    have hh : 0 < #(misses D (Insert.insert ∅ H)) := by exact_mod_cast hn.trans_le h₀
    obtain ⟨s,hs,sz,he⟩ := extend g.1 (card_pos.mp hh) C
    refine ⟨grow D s,grow_built g (mem_filter.mp hs).2,by rw [sz,eq,pow_succ,mul_comm],?_⟩
    have hp (D : Finset (Finset A)) : 0 ≤ potential D C := sum_nonneg fun _ _ => (exp_pos _).le
    apply le_of_mul_le_mul_right _ hn
    refine (mul_le_mul_of_nonneg_left h₀ (hp _)).trans (he.trans
      ((pow_le_pow_left₀ (hp _) hi 2).trans_eq ?_))
    rw [mul_pow,←exp_nat_mul,mul_mul_mul_comm (N A:ℝ) (exp _),← exp_add]
    push_cast
    rw [pow_succ,← sq]
    congr 2
    ring

theorem dense_code (C H : Finset (Finset A)) (h : ∅ ∉ H) (pH : 0 < #H)
    (a : 0 < Fintype.card A) (p₁ : 0 < p) (p₂ : p ≤ 1/2) (pc : p*N A = (#C:ℝ))
    (thin : 16*Fintype.card A*(#H:ℝ) ≤ p^2*N A) :
    ∃ D E : Finset (Finset A), lin D ∧ #E ≤ Fintype.card A ∧ test D = test E ∧
      p * #D ≤ 8*Fintype.card A ∧ (∀ s ∈ D,s ∉ H) ∧ ∀ s,p*#D/4 ≤ (hits D C s:ℝ) := by
  let δ := (2*#H:ℝ)/N A
  have hn : (0:ℝ) < N A := by positivity
  have hh : δ*N A = 2*#H := div_mul_cancel₀ _ hn.ne'
  have hc : (1:ℝ) ≤ #H := by exact_mod_cast pH
  have hH : (#(Insert.insert ∅ H):ℝ) ≤ δ*N A := by rw [hh,card_insert_of_notMem h];push_cast;linarith
  obtain ⟨j,u,v⟩ := depth a p₁ (by linarith)
  have he : (2:ℝ)^j * #H ≤ p/2*N A := by
    apply le_of_mul_le_mul_left _ p₁
    linarith [mul_le_mul_of_nonneg_right v (Nat.cast_nonneg #H)]
  have l : j ≤ Fintype.card A := by
    have z := mul_le_mul_of_nonneg_right p₂ hn.le
    have b := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^j)
    have ht : (2:ℝ)^j ≤ N A := by linarith
    unfold N at ht
    push_cast at ht
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp ht
  have hd : 0 ≤ δ := by unfold δ;positivity
  have hy : δ*2^j ≤ 1 := by
    apply le_of_mul_le_mul_right _ hn
    rw [mul_right_comm,hh]
    linarith [mul_le_mul_of_nonneg_right p₂ hn.le]
  have hz : (j:ℝ)*δ ≤ p/16 := by
    apply le_of_mul_le_mul_right _ hn
    rw [mul_assoc,hh]
    have hj := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l : (j:ℝ) ≤ Fintype.card A)
      (Nat.cast_nonneg #H : (0:ℝ) ≤ #H)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p₂ p₁.le) hn.le]
  obtain ⟨D,⟨g,_,t,E,k,w⟩,eq,b⟩ := density_rec h pc hH hd hy
  refine ⟨D,E,g,k.trans l,w,by simpa [eq] using v,t,fun s => ?_⟩
  have he₁ : exp (-(hits D C s:ℝ)) ≤ potential D C :=
    single_le_sum (f:=penalty D C) (fun _ _ => (exp_pos _).le) (mem_univ s)
  have he₂ : (N A:ℝ) ≤ exp (Fintype.card A) := by
    unfold N
    rw [Nat.cast_pow,Nat.cast_ofNat,show exp (Fintype.card A) =
      exp 1 ^ Fintype.card A by rw [← exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have f := (he₁.trans b).trans (mul_le_mul_of_nonneg_right he₂ (exp_pos _).le)
  rw [← exp_add,exp_le_exp] at f
  rw [eq,Nat.cast_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ (2:ℝ)^j)]

end ParityComposition.Code
