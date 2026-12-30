module
public import Proofs.Paired.Faces

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n m : ℕ}

theorem glued_closed {x : C K (n+1)} (hg : glued K n m x) : bd K n x = 0 := by
  obtain ⟨a,e,he,rfl,h⟩ := hg
  apply Finsupp.ext
  intro b
  let P (s : ℝ) (t : Fin m × Fin (n+1)) := face (K := K) a t = b ∧ orientation e t = s
  have hc : Fintype.card {t // P 1 t} = Fintype.card {t // P (-1) t} :=
    Fintype.card_eq.mpr (h b)
  rw [Fintype.card_subtype,Fintype.card_subtype] at hc
  have count (s : ℝ) : (∑ t, if P s t then (1:ℝ) else 0) = (univ.filter (P s)).card :=
    sum_boole (P s) univ
  have eq : (∑ t, (if P 1 t then (1:ℝ) else 0)) - (∑ t, if P (-1) t then (1:ℝ) else 0) = 0 := by
    rw [count,count,hc,sub_self]
  change Finsupp.toFun (bd K n (listChain (K := K) a e (fun _ => 1))) b = 0
  rw [boundary]
  rw [← sum_sub_distrib] at eq
  refine Eq.trans (sum_congr rfl ?_) eq
  intro t _
  by_cases h : face (K := K) a t = b
  · rcases signs e he t with h'|h' <;> norm_num [P,h,h']
  · simp [P,h]

end ProductVolume.Singular.Paired
