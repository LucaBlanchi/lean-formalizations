module
public import Proofs.Pencil.Net
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable [Finite K]

def psi (z : K) : ℝ := (if z = 0 then (Nat.card K : ℝ) else 0) - 1

@[simp] theorem avg_psi (z : K) : avg (fun t : K => psi (z+t)) = 0 := by
  let := Fintype.ofFinite K
  rw [avg_sum]
  have e : ∀ t : K, z + t = 0 ↔ t = -z := fun _ => by rw [add_comm,eq_neg_iff_add_eq_zero]
  simp [psi,Finset.sum_sub_distrib,e,Nat.card_eq_fintype_card]

theorem vanish {X : Type} [Finite X] [Nonempty X] (g : X → K → ℝ)
    (shift : ∀ t : K, avg (fun x => g x 0) = avg (fun x => g x t))
    (h : ∀ x, avg (g x) = 0) : avg (fun x => g x 0) = 0 := by
  calc
    _ = avg (fun _t : K => avg (fun x => g x 0)) := (avg_const _).symm
    _ = avg (fun t : K => avg (fun x => g x t)) := avg_congr shift
    _ = avg (fun x => avg (g x)) := (avg_comm g).symm
    _ = 0 := by simp [h]

variable [Finite W]

theorem orthogonal (u v : Dual K W) (hne : ¬(u = 0 ∧ v = 0)) :
    avg (fun a : W × W => psi (u a.1 + v a.2)) = 0 := by
  have hn : ∃ a : W × W, u a.1 + v a.2 ≠ 0 := by
    by_contra! h
    exact hne ⟨LinearMap.ext fun x => by simpa using h (x,0),
      LinearMap.ext fun y => by simpa using h (0,y)⟩
  obtain ⟨a,ha⟩ := hn
  let g (w : W × W) (t : K) := psi (u w.1 + v w.2 + t)
  have he (t : K) : avg (fun w => g w 0) = avg (fun w => g w t) := by
    let r := t / (u a.1 + v a.2)
    symm
    apply avg_equiv (Equiv.addRight (r • a))
    intro w
    simp only [g,Equiv.coe_addRight,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      map_add,map_smul,smul_eq_mul,add_zero]
    congr 1
    unfold r
    rw [add_add_add_comm (u w.1) _ (v w.2),← mul_add,div_mul_cancel₀ _ ha]
  simpa [g] using vanish g he (fun w => avg_psi _)

end WordTests.Pencil
