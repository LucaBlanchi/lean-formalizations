module

public import Proofs.And
import Mathlib.Tactic.Linarith

/-! The two independent obstructions for exact sums of squares. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {q r : ℕ}

omit [Fintype A] in
theorem low_product {u v : Vec (Cube A)} (hu : u ∈ low A (q+1)) (hv : v ∈ low A (r+1)) :
    (fun x => u x*v x) ∈ low A (q+r+1) := by
  induction hu using Submodule.span_induction with
  | zero => simp;exact (low A _).zero_mem
  | add _ _ _ _ h k => simpa [Pi.add_def,add_mul] using Submodule.add_mem _ h k
  | smul a _ _ h => simpa [Pi.smul_def,mul_assoc] using (low A _).smul_mem a h
  | mem u hu =>
    obtain ⟨n,hn,a,rfl⟩ := hu
    apply low_mono (show n+r+1 ≤ q+r+1 by omega)
    clear hn
    induction n with
    | zero => simpa [character] using hv
    | succ n ih =>
      rw [Nat.succ_add]
      simpa [character,Fin.prod_univ_succ,mul_assoc] using low_more (ih (fun i => a i.succ)) (a 0)

omit [Fintype A] in
theorem sos_degree {f : Cube A → Bool} (h : sos f q) :
    (fun x => sign (f x)) ∈ low A (q+q+1) := by
  have hh (b : Bool) : (fun x => if f x = b then (1:ℝ) else 0) ∈ low A (q+q+1) := by
    obtain ⟨I,hi,v,hv,he⟩ := h b
    rw [← funext he]
    convert (low A _).sum_mem (t:=univ) (fun i _ => low_product (hv i) (hv i)) using 1
    ext x;rw [Finset.sum_apply];rfl
  convert (low A _).sub_mem (hh false) (hh true) using 1
  ext x;cases e : f x <;>simp [e]

omit [Fintype A] in
theorem sos_fix (h : sos (xorFn (conjunction A) (parity B)) q) :
    sos (conjunction A) q := by
  let τ (x : Cube A) : Cube (A ⊕ B) := combine x (fun _ => false)
  have hu : ∀ i, (∃ c, ∀ x, sign (τ x i) = c) ∨ ∃ j c, ∀ x, sign (τ x i) = c*sign (x j) := by
    intro i
    cases i with
    | inl a => exact Or.inr ⟨a,1,fun x => (one_mul _).symm⟩
    | inr b => exact Or.inl ⟨1,fun _ => rfl⟩
  intro b
  obtain ⟨I,hi,v,hv,he⟩ := h b
  refine ⟨I,hi,fun x => v (τ x),fun i => substitute τ hu (hv i),fun x => ?_⟩
  have e : xorFn (conjunction A) (parity B) (τ x) = conjunction A x := by
    change Bool.xor (conjunction A x) (parity B (fun _ => false)) = _
    simp [parity]
  simpa only [e] using he (τ x)

theorem and_correlation [Nonempty A] :
    inner (fun x => sign (parity A x)) (fun x => sign (conjunction A x)) ≠ 0 := by
  let a : Cube A := fun _ => true
  have hh := parity_orthogonal (low_constant (B:=A) 1) (Fintype.card_pos (α:=A))
  have he : (fun x => sign (conjunction A x)) = (fun _ => 1) - (2 : ℝ) • basis a := by
    ext x
    by_cases h : x=a
    · simp [conjunction,basis,h,a];norm_num
    simp [conjunction,basis,show x ≠ fun _ => true from h,a]
  rw [he,sub_right,scale_right,hh,basis_right]
  cases parity A a <;>norm_num

theorem xor_correlation [Nonempty A] :
    inner (fun x => sign (parity (A ⊕ B) x)) (fun x => sign (xorFn (conjunction A) (parity B) x)) ≠ 0 := by
  let e : Cube (A ⊕ B) ≃ Cube A × Cube B :=
    ⟨fun z => (z ∘ .inl,z ∘ .inr),fun p => combine p.1 p.2,
      by intro z;ext i;cases i <;>rfl,by intro p;rfl⟩
  have h (x : Cube A) (y : Cube B) :
      sign (parity (A ⊕ B) (combine x y)) * sign (xorFn (conjunction A) (parity B) (combine x y)) =
        sign (parity A x) * sign (conjunction A x) := by
    rw [parity_sign,Fintype.prod_sum_type]
    change (∏ i, sign (x i)) * (∏ i, sign (y i)) *
      sign (Bool.xor (conjunction A x) (parity B y)) = _
    rw [← parity_sign,← parity_sign,sign_xor,mul_mul_mul_comm,sign_mul,mul_one]
  rw [inner,← e.symm.sum_comp,Fintype.sum_prod_type_right]
  change ∑ y : Cube B, ∑ x : Cube A, sign (parity (A ⊕ B) (combine x y)) *
    sign (xorFn (conjunction A) (parity B) (combine x y)) ≠ 0
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') and_correlation

theorem sos_lower [Nonempty A] (h : sos (xorFn (conjunction A) (parity B)) q) :
    max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2) ≤ q := by
  apply max_le (and_lower (sos_fix h))
  by_contra! hq
  apply xor_correlation (A:=A) (B:=B)
  convert parity_orthogonal (sos_degree h) (by rw [Fintype.card_sum];omega) using 3

end ParityComposition
