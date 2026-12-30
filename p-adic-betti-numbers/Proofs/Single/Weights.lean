module

public import Proofs.Single.Decode

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

variable (S : Set (Expr X T)) [Fintype X] [Fintype I]

variable [Fintype D] [NeZero (Nat.card Q : K)]

theorem weight (K : Type) [Field K] [NeZero (Nat.card Q : K)] :
    finrank K (pack P ρ keep S K).range =
    finrank K (P.Cell K) * finrank K (Expr.sol S (Expr.trans K ρ)) +
      (1 + ∑ i, if keep i then finrank K (P.Bit K (some i)) else 0) := by
  rw [LinearMap.finrank_range_of_inj (inj_pack _ _ _ _)]
  unfold Data
  rw [finrank_prod,finrank_pi_fintype,finrank_pi_fintype,Fintype.sum_option]
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,smul_eq_mul]
  have hn : bits P K keep none = (mean K ⊤).range := by simp [bits,survives,Panel.Bit,Panel.aux]
  rw [hn,mean_range,Subgroup.index_top]
  congr 2
  apply sum_congr rfl
  intro i _
  by_cases h : keep i
  · have hb : bits P K keep (some i) = P.Bit K (some i) := ite_eq_left (show survives keep (some i) from h)
    rw [hb]; simp [h]
  have hb : bits P K keep (some i) = ⊥ := ite_eq_right (show ¬survives keep (some i) from h)
  rw [hb]; simp [h]

def mass (a : Prop) (n : ℕ) := if a then n else 0

theorem digits {p n : ℕ} (hp : 1 < p) (u : ℕ) (hu : u < p^n) :
    ∃ k : Fin n × Fin (p-1) → Prop, (∑ i, mass (k i) ((p-1)*p^i.1.val)) = (p-1)*u := by
  induction n generalizing u with
  | zero =>
    simp at hu
    exact ⟨fun _ => False, by simp [hu,mass]⟩
  | succ n ih =>
    have hp' : 0 < p := by omega
    obtain ⟨k,hk⟩ := ih (u/p) (by rwa [Nat.div_lt_iff_lt_mul hp',← pow_succ])
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (p-1)))) (n := u%p)
      (by rw [card_univ,Fintype.card_fin]; have := Nat.mod_lt u hp'; omega)
    refine ⟨fun i => Fin.cases (i.2 ∈ s) (fun j => k (j,i.2)) i.1, ?_⟩
    rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one]
    unfold mass at *
    have hc : (∑ y : Fin (p-1), mass (y ∈ s) (p-1)) = u%p*(p-1) := by
      trans ∑ y : Fin (p-1), if y ∈ s then p-1 else 0
      · apply sum_congr rfl; intro y _; by_cases h : y ∈ s <;> simp [mass,h]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hs,smul_eq_mul]
    unfold mass at hc; rw [hc]
    rw [Fintype.sum_prod_type] at hk
    have hh := congrArg (fun m => m * p) hk
    simp only [sum_mul,ite_mul,zero_mul,mul_assoc,← pow_succ] at hh
    rw [hh]
    have := Nat.mod_add_div u p
    nlinarith [congrArg (fun a => (p-1)*a) this]

end PadicBetti.Single
