module
public import Proofs.ProductCost

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {P Q : MvPolynomial σ K} {L : List (MvPolynomial σ K)} {n D : ℕ}

theorem span_mul {T : List (MvPolynomial σ K)}
    (h : Q ∈ Submodule.span K {A | A ∈ L}) (ht : ∀ A ∈ L, A * P ∈ T) :
    Q * P ∈ Submodule.span K {A | A ∈ T} := by
  induction h using Submodule.span_induction with
  | mem A ha => exact Submodule.subset_span (ht A ha)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ v w => rw [add_mul]; exact Submodule.add_mem _ v w
  | smul a _ _ v => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ v

/-- Replay an ordinary proof with every line multiplied by P. The initial proof U
already contains the product of P with the extra input H. -/
theorem weighted {U : List (MvPolynomial σ K)} {H : MvPolynomial σ K}
    (hu : Valid F false U) (hp : H * P ∈ U) (h : Valid (insert H F) false L) :
    ∃ T, Valid F false T ∧ U ⊆ T ∧ (∀ Q ∈ L, Q * P ∈ T) ∧
      cost T ≤ cost U + cost L * (1 + expense P) := by
  induction h with
  | nil => exact ⟨U,hu,List.Subset.refl _,by simp,by simp [cost]⟩
  | @cons Q L st _ ih =>
    obtain ⟨T,ht,hus,hm,hc⟩ := ih
    have ext : ∃ V, Valid F false V ∧ T ⊆ V ∧ Q * P ∈ V ∧
        cost V ≤ cost T + Q.support.card * (1 + expense P) := by
      have append (e : Step F false T (Q * P)) : ∃ V, Valid F false V ∧ T ⊆ V ∧ Q * P ∈ V ∧
          cost V ≤ cost T + Q.support.card * (1 + expense P) := by
        refine ⟨_,.cons e ht,List.subset_cons_of_subset _ (List.Subset.refl _),List.mem_cons_self,?_⟩
        rw [cost_cons,add_comm]
        exact Nat.add_le_add_left ((product_card ..).trans
          (Nat.mul_le_mul_left _ ((card_expense P).trans (Nat.le_add_left _ _)))) _
      cases st with
      | zero => apply append; rw [zero_mul]; exact .zero
      | root hr => contradiction
      | var i e => apply append; rw [mul_right_comm]; exact .var i (hm _ e)
      | linear u => exact append (.linear (span_mul u hm))
      | input f =>
        rcases f with rfl|f
        · exact ⟨T,ht,List.Subset.refl _,hus hp,Nat.le_add_right _ _⟩
        obtain ⟨V,hv,hsub,he,hb⟩ := extend_mul (.cons (.input f) ht) List.mem_cons_self P
        refine ⟨V,hv,fun _ e => hsub (List.mem_cons_of_mem _ e),he,?_⟩
        rw [cost_cons] at hb
        rw [mul_add,mul_one]; omega
    obtain ⟨V,hv,hsub,he,hb⟩ := ext
    refine ⟨V,hv,fun _ e => hsub (hus e),?_,?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl|e
      · exact he
      · exact hsub (hm A e)
    · rw [cost_cons,add_mul]; omega

theorem remove_root {U : List (MvPolynomial σ K)} (hu : Valid F false U)
    (hp : P^2 ∈ U) (h : Valid (insert P F) false L) (one : 1 ∈ L) :
    ∃ T, Valid F false T ∧ 1 ∈ T ∧ cost T ≤ cost U + cost L * (3 + expense P) := by
  rw [sq] at hp
  obtain ⟨V,hv,_,hm,hc⟩ := weighted hu hp h
  have he := hm 1 one
  rw [one_mul] at he
  obtain ⟨T,ht,_,hn,hb⟩ := weighted (P := 1) (H := P) hv (by simpa) h
  refine ⟨T,ht,by simpa using hn 1 one,?_⟩
  have d : expense (1 : MvPolynomial σ K) = 1 := by simp [expense]
  rw [d] at hb
  nlinarith

theorem pc_cost (h : Trace F L n) (one : 1 ∈ L) (hd : ∀ P ∈ L, P.totalDegree ≤ D) :
    ∃ T, Valid F false T ∧ 1 ∈ T ∧
      cost T ≤ cost L * (4 + cost L * (D + cost L))^n := by
  induction n generalizing F with
  | zero => exact ⟨L,ordinary h rfl,one,by simp⟩
  | succ n ih =>
    obtain ⟨P,hP,h',U,hU,h2,hc⟩ := first_root h rfl
    obtain ⟨L',hL',ho,hs⟩ := ih h'
    obtain ⟨T,ht,he,hb⟩ := remove_root hU h2 hL' ho
    refine ⟨T,ht,he,hb.trans ?_⟩
    have ex : expense P ≤ cost L * (D + cost L) :=
      Nat.mul_le_mul (cost_mem hP) (Nat.add_le_add (hd P hP) (cost_mem hP))
    let B := 4 + cost L * (D + cost L)
    have hpos : 1 ≤ B^n := Nat.one_le_pow _ _ (by unfold B; omega)
    rw [pow_succ,← mul_assoc]
    have h1 := Nat.mul_le_mul_left (cost L) hpos
    have h2 := Nat.mul_le_mul hs (show 3 + expense P ≤ B - 1 by unfold B; omega)
    change _ ≤ cost L * B^n * B
    have heq : B = B - 1 + 1 := by unfold B; omega
    calc
      _ ≤ cost L * B^n + cost L * B^n * (B - 1) := Nat.add_le_add
        (hc.trans (by simpa using h1)) h2
      _ = cost L * B^n * (B - 1 + 1) := by ring
      _ = _ := by rw [← heq]

end RadicalPC.Size
