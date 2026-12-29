module

public import Proofs.Chains

@[expose] public section

namespace ProductVolume
namespace Singular

variable {n : ℕ}

def interchange (p : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  if _h : p.1.val ≤ p.2.val then (p.2.succ,⟨p.1.val, by omega⟩)
  else (p.2.castSucc,⟨p.1.val-1,by omega⟩)

theorem interchange_involutive (p : Fin (n+2) × Fin (n+1)) :
    interchange (interchange p) = p := by
  rcases p with ⟨i,j⟩
  simp only [interchange]
  split <;> dsimp only [Fin.val_succ,Fin.val_castSucc] <;> split <;>
    apply Prod.ext <;> apply Fin.ext <;>
    simp only [Fin.val_castSucc,Fin.val_succ] at * <;> omega

theorem interchange_ne (p : Fin (n+2) × Fin (n+1)) : interchange p ≠ p := by
  intro h
  have he := congrArg Prod.fst h
  unfold interchange at he
  split at he <;> simp only [Fin.ext_iff, Fin.val_castSucc,Fin.val_succ] at he <;> omega

theorem interchange_face (p : Fin (n+2) × Fin (n+1)) :
    (interchange p).1.succAbove ∘ (interchange p).2.succAbove =
      p.1.succAbove ∘ p.2.succAbove := by
  funext k
  apply Fin.ext
  unfold interchange
  split <;> simp only [Function.comp_apply, Fin.succAbove] <;>
    split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

theorem interchange_sign (p : Fin (n+2) × Fin (n+1)) :
    (-1:ℝ)^(interchange p).1.val * (-1:ℝ)^(interchange p).2.val =
      -((-1:ℝ)^p.1.val * (-1:ℝ)^p.2.val) := by
  simp only [← pow_add,interchange]
  split
  · simp only [Fin.val_succ]
    rw [show p.2.val+1+p.1.val = (p.1.val+p.2.val)+1 by omega,pow_succ,mul_neg_one]
  · simp only [Fin.val_castSucc]
    rw [show p.1.val+p.2.val = p.2.val+(p.1.val-1)+1 by omega,pow_succ,mul_neg_one,neg_neg]

theorem cancel_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : (Fin n → Fin (n+2)) → E) :
    ∑ i : Fin (n+2), ∑ j : Fin (n+1),
      (-1:ℝ)^i.val • (-1:ℝ)^j.val • x (i.succAbove ∘ j.succAbove) = 0 := by
  let f := fun p : Fin (n+2) × Fin (n+1) =>
    (-1:ℝ)^p.1.val • (-1:ℝ)^p.2.val • x (p.1.succAbove ∘ p.2.succAbove)
  rw [← Fintype.sum_prod_type f]
  refine Finset.sum_involution (fun p _ => interchange p) ?_
    (fun p _ _ => interchange_ne p) (fun _ _ => Finset.mem_univ _)
    (fun p _ => interchange_involutive p)
  intro p _
  simp only [f,smul_smul,interchange_face,interchange_sign,neg_smul,add_neg_cancel]

end Singular
end ProductVolume
