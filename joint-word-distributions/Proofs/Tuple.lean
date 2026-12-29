module
public import Proofs.Fixed

@[expose] public section
noncomputable section
namespace WordTests
open Finset
variable {G : Type} [Group G] [Finite G] {r : ℕ}

theorem product_zero (N : Normal G) (b : Fin r → G → ℝ) (i : Fin r)
    (h : ∀ x, avg (fun n : N.val => b i (x*n.val)) = 0) (x : Fin r → G) :
    avg (fun y : Fin r → N.val => ∏ j, b j ((x * lift r N.val.subtype y) j)) = 0 := by
  let f (y : Fin r → N.val) := ∏ j, b j (x j * (y j).val)
  have he (y : Fin r → N.val) : avg (fun n : N.val => f (y * axis i n)) = 0 := by
    let C := ∏ j ∈ univ.erase i, b j (x j * (y j).val)
    have e (n : N.val) : f (y * axis i n) = b i (x i * (y i).val * n.val) * C := by
      unfold f
      rw [← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · simp [mul_assoc]
      exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    simp only [e,avg_mul,h,zero_mul]
  change avg f = 0
  calc
    _ = avg (fun n : N.val => avg fun y => f (y * axis i n)) := by
      exact (avg_const _ (X := N.val)).symm.trans (avg_congr fun n => (right f (axis i n)).symm)
    _ = _ := (avg_comm (fun n : N.val => fun y => f (y * axis i n))).trans
      ((avg_congr he).trans (avg_const _))

theorem visible (h : FaithfulTuple r G) : Visible r G := by
  obtain ⟨p,hp⟩ := h
  choose b hb hc using fun i => factor (p i)
  refine ⟨fun y => ∏ j, b j (y j),by simp [hb],?_⟩
  intro M hm hn x
  let N : Normal G := ⟨M,hm⟩
  have hw : ∃ i, ¬∀ n : N.val, (p i).ρ n.val = 1 := by
    by_contra! h
    apply hn
    exact bot_unique fun g hg => Subgroup.mem_bot.mpr (hp g fun i => h i ⟨g,hg⟩)
  obtain ⟨i,hi⟩ := hw
  exact product_zero N b i (hc i N hi) x

theorem visibility : Visible r G ↔ FaithfulTuple r G := ⟨faithful,visible⟩

end WordTests
