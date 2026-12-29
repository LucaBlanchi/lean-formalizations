module

public import Proofs.SOSLower

/-! Split the parity coordinates to balance the two amplitude degrees. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B I : Type} [Fintype A] [Fintype B] {q : ℕ}

omit [Fintype A] in
theorem low_prod (s : Finset I) (f : I → Vec (Cube A)) (h : ∀ i, f i ∈ low A 2) :
    (fun x => ∏ i ∈ s, f i x) ∈ low A (#s+1) := by
  induction s using Finset.induction_on with
  | empty => simpa using low_constant (B:=A) 1
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj]
    simpa [prod_insert hj,mul_comm] using low_product ih (r:=1) (h j)

omit [Fintype A] in
theorem low_bit (i : A) : (fun x => sign (x i)) ∈ low A 2 := by
  simpa using low_more (low_constant (B:=A) 1) i

theorem conjunction_degree (A : Type) [Fintype A] :
    (fun x => sign (conjunction A x)) ∈ low A (Fintype.card A+1) := by
  let f (i : A) (x : Cube A) : ℝ := if x i then 1 else 0
  have hf (i : A) : f i ∈ low A 2 := by
    have hu := low_mono (Nat.le_succ 1) (low_constant (B:=A) 1)
    convert (low A 2).smul_mem (2:ℝ)⁻¹ ((low A 2).sub_mem hu (low_bit i)) using 1
    ext x;cases e : x i <;>norm_num [f,e]
  have h := low_prod univ f hf
  rw [card_univ] at h
  convert (low A _).sub_mem (low_mono (Nat.succ_pos _) (low_constant (B:=A) 1))
    ((low A _).smul_mem (2:ℝ) h) using 1
  ext x
  by_cases hx : x = fun _ => true
  · norm_num [conjunction,hx,f]
  have hn : ∃ i, x i = false := by
    by_contra! h
    exact hx (funext fun i => by simpa using h i)
  obtain ⟨i,hi⟩ := hn
  have hz : ∏ i,f i x = 0 := prod_eq_zero (mem_univ i) (by simp [f,hi])
  simp [conjunction,hx,hz]

omit [Fintype A] [Fintype B] in
theorem bits_square (s : Finset B) (x : Cube (A ⊕ B)) :
    (∏ i ∈ s,sign (x (.inr i)))*(∏ i ∈ s,sign (x (.inr i))) = 1 := by
  simp [← prod_mul_distrib]

omit [Fintype A] in
theorem sos_amplitude {f : Cube A → Bool} {u v : Vec (Cube A)}
    (hu : u ∈ low A (q+1)) (hv : v ∈ low A (q+1))
    (h₁ : ∀ x,u x*u x = 1) (h₂ : ∀ x,v x*v x = 1)
    (he : ∀ x,u x*v x = sign (f x)) : sos f q := by
  intro b
  let w (x : Cube A) := (u x + sign b*v x)/2
  refine ⟨Unit,inferInstance,fun x _ => w x,fun _ => ?_,fun x => ?_⟩
  · convert (low A _).smul_mem (2:ℝ)⁻¹ ((low A _).add_mem hu ((low A _).smul_mem (sign b) hv)) using 1
    ext x;simp [w];ring
  simp only [inner,Fintype.sum_unique,w]
  have eq : (u x+sign b*v x)/2*((u x+sign b*v x)/2) =
      (u x*u x + 2*sign b*(u x*v x) + (sign b*sign b)*(v x*v x))/4 := by ring
  rw [eq,h₁,h₂,he,sign_mul]
  cases f x <;>cases b <;>norm_num

theorem sos_upper (A B : Type) [Fintype A] [Fintype B] :
    sos (xorFn (conjunction A) (parity B))
      (max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2)) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s:= (univ : Finset B)) (n:=(Fintype.card B-Fintype.card A)/2) (by rw [card_univ];omega)
  let bits (s : Finset B) (x : Cube (A ⊕ B)) := ∏ i ∈ s,sign (x (.inr i))
  have hb (s : Finset B) : bits s ∈ low (A ⊕ B) (#s+1) :=
    low_prod (A:=A ⊕ B) s (fun i x => sign (x (.inr i))) (fun i => low_bit _)
  let g (x : Cube (A ⊕ B)) := sign (conjunction A (x ∘ .inl))
  have hg : g ∈ low (A ⊕ B) (Fintype.card A+1) :=
    substitute (A:=A ⊕ B) (fun x => x ∘ .inl) (fun i => Or.inr ⟨.inl i,1,fun x => (one_mul _).symm⟩)
      (conjunction_degree A)
  refine sos_amplitude (u:=fun x => g x*bits s x) (v:=bits sᶜ)
    (low_mono (by omega) (low_product hg (hb s))) (low_mono (by rw [card_compl];omega) (hb sᶜ))
    (fun x => ?_) (bits_square _) (fun x => ?_)
  · rw [mul_mul_mul_comm];simp [g,bits,bits_square]
  rw [mul_assoc]
  simp only [bits,prod_mul_prod_compl,xorFn,sign_xor,g,parity_sign,Function.comp_apply]

theorem sos_exact (A B : Type) [Fintype A] [Fintype B] [Nonempty A] :
    sosCost (xorFn (conjunction A) (parity B)) =
      max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2) := by
  unfold sosCost
  let s := {q | sos (xorFn (conjunction A) (parity B)) q}
  exact le_antisymm (Nat.sInf_le (s:=s) (sos_upper A B))
    (sos_lower (A:=A) (B:=B) (Nat.sInf_mem (s:=s) ⟨_,sos_upper A B⟩))

end ParityComposition
