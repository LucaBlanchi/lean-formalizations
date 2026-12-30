module
public import Proofs.Paired.Integral

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n m : ℕ}

def glued (K : Family) (n m : ℕ) (x : C K (n+1)) : Prop :=
  ∃ (a : Fin m → K.obj (n+1)) (e : Fin m → ℝ),
    (∀ i, e i = 1 ∨ e i = -1) ∧ x = listChain (K := K) a e (fun _ => 1) ∧
    ∀ b : K.obj n, Nonempty
      ({t : Fin m × Fin (n+1) // face (K := K) a t = b ∧ orientation e t = 1} ≃
       {t : Fin m × Fin (n+1) // face (K := K) a t = b ∧ orientation e t = -1})

lemma match_faces (a : Fin m → K.obj (n+1)) (e : Fin m → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (h : bd K n (listChain (K := K) a e (fun _ => 1)) = 0) :
    glued K n m (listChain (K := K) a e (fun _ => 1)) := by
  refine ⟨a,e,he,rfl,fun b => ?_⟩
  let P (s : ℝ) (t : Fin m × Fin (n+1)) := face (K := K) a t = b ∧ orientation e t = s
  have g : Finsupp.toFun (bd K n (listChain (K := K) a e (fun _ => 1))) b = 0 := by
    rw [h]; rfl
  rw [boundary] at g
  have eq : (∑ t, (if P 1 t then (1:ℝ) else 0)) - (∑ t, if P (-1) t then (1:ℝ) else 0) = 0 := by
    rw [← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl ?_) g
    intro t _
    by_cases h : face (K := K) a t = b
    · rcases signs e he t with h'|h' <;> norm_num [P,h,h']
    · simp [P,h]
  apply Fintype.card_eq.mp
  change Fintype.card {t // P 1 t} = Fintype.card {t // P (-1) t}
  rw [Fintype.card_subtype,Fintype.card_subtype]
  have count (s : ℝ) : (∑ t, if P s t then (1:ℝ) else 0) = (univ.filter (P s)).card :=
    sum_boole (P s) univ
  rw [count,count] at eq
  exact_mod_cast sub_eq_zero.mp eq

end ProductVolume.Singular.Paired
