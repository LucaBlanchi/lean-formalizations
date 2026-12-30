module
public import Proofs.Volume.Wiring

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Digits Diagonal Obstruction
def trialAt (L : ℕ) (k : ℕ) (s : Seq) (y : Exact (Bar.bd (K L) 2)) : Prop :=
  ∀ i, tag i = k → (out i).Dom → ∃ (w : Bar.C (K L) 3) (z : ℝ),
    Bar.bd (K L) 2 w = mark (pin L 0 i) (pin L 1 i) ∧ ‖w‖ ≤ z + 1 ∧
       (output i : ℝ) ≤ z + 1 ∧ y.val w = s k * z

theorem experiment : ∃ L, ∃ T : Seq →ₗ[ℝ] Exact (Bar.bd (K L) 2),
    (∀ s, ‖T s‖ ≤ ‖s‖) ∧ ∀ s k, trialAt L k s (T s) := by
  obtain ⟨L,hL⟩ := samples
  choose S hS using hL
  obtain ⟨G,grp,j,⟨p⟩,r,hr⟩ := wire L
  let T := (restrictExact (Bar.bd (K L) 2) (Bar.bd G 2) (Bar.induced r 2)
    (Bar.induced r 3) (Bar.induced_bd r)).comp (assemble p S tag)
  refine ⟨L,T,fun s => ?_,fun s k i hi hd => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    exact ((assemble p S tag s).val.le_opNorm (Bar.induced r 3 w)).trans
      (mul_le_mul (assemble_bound p S tag s) (induced_contract r w) (norm_nonneg _) (norm_nonneg _))
  have ho : output i ∈ out i := by rw [output,dite_eq_left hd];exact ⟨hd,rfl⟩
  obtain ⟨g,ht,ha,hb,hx,hy⟩ := realize_pin L ho
  have he : r.comp g = j.comp (inc i) :=
    uniq (by rw [MonoidHom.comp_apply,ht];exact hr i 2 (by decide))
      (by rw [MonoidHom.comp_apply,ha];exact hr i 3 (by decide))
      (by rw [MonoidHom.comp_apply,hb];exact hr i 4 (by decide))
  refine ⟨Bar.induced g 3 (S i).w,(S i).f (S i).w,?_,
    (induced_contract _ _).trans (S i).near,(S i).price,?_⟩
  · rw [← Bar.induced_bd,(S i).hw,map_mark,(hS i).1,(hS i).2,hx,hy]
  have e : (Bar.induced r 3).comp (Bar.induced g 3) =
      (Bar.induced j 3).comp (Bar.induced (inc i) 3) := by
    apply Bar.gen_ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,Bar.induced_gen]
    apply congrArg Bar.gen
    exact congrArg (fun f : E →* G => f ∘ x) he
  change (assemble p S tag s).val (((Bar.induced r 3).comp (Bar.induced g 3)) (S i).w) = _
  rw [e,← hi]
  exact assemble_on p S tag s i

end ZeroSeminorm.Vol
