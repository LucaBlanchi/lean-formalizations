module
public import Proofs.Paired.Faces

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset Chain
variable {K : Family} {n : ℕ} {I : Type*} [Fintype I]

lemma copies (a : I → K.obj (n+1)) (e : I → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1) (m : I → ℕ)
    (h : bd K n (listChain (K := K) a e (fun i => (m i : ℝ))) = 0) :
    glued K n (∑ i, m i) (listChain (K := K) a e (fun i => (m i : ℝ))) := by
  let J := Σ i, Fin (m i)
  let F : Fin (∑ i, m i) ≃ J :=
    Fintype.equivOfCardEq (by simp [J,Fintype.card_sigma])
  let g (j : J) := e j.1 • basis (a j.1)
  have eq : listChain (K := K) a e (fun i => (m i : ℝ)) =
      listChain (K := K) (fun i => a (F i).1) (fun i => e (F i).1) (fun _ => 1) := by
    refine Eq.trans ?_ (b := ∑ j : J, g j) ?_
    · rw [Fintype.sum_sigma]
      simp only [listChain,g,sum_const,card_univ,Fintype.card_fin,
        mul_smul,Nat.cast_smul_eq_nsmul]
    · simpa only [listChain,one_mul] using (F.sum_comp g).symm
  rw [eq] at h ⊢
  exact match_faces _ _ (fun i => he _) h

end ProductVolume.Singular.Paired
