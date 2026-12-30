module
public import Proofs.Ordinary.Bridge

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]
variable {K : Subgroup (GroupAt p)} {c d : cycles K R} {s t : Cells2 K R}

lemma lift_edges (b : K → Edges p R)
    (h : ∀ g j : K, right g (b j) - b (g*j) + b g = 0) :
    ∃ u : Edges p R, ∀ g : K, right g u - u = b g := by
  have one (i : Roles p) : ∃ v : GroupAt p → R, ∀ g : K, ∀ z, v (z*g)-v z = (b g i).1 z :=
    potential K _ (fun g j z => congrFun (congrArg Prod.fst (congrFun (h g j) i)) z)
  have two (i : Roles p) : ∃ v : GroupAt p → R, ∀ g : K, ∀ z, v (z*g)-v z = (b g i).2 z :=
    potential K _ (fun g j z => congrFun (congrArg Prod.snd (congrFun (h g j) i)) z)
  choose r hr using one
  choose s hs using two
  exact ⟨fun i => (r i,s i),fun g => funext fun i => Prod.ext (funext (hr i g)) (funext (hs i g))⟩

lemma forward (c : cycles K R) : ∃ t : Cells2 K R, Link c t := by
  let b (g : K) (z : GroupAt p) := c.val (tail K z) g
  have hb (g j : K) (z : GroupAt p) : b j (z*g) - b (g*j) z + b g z = c.val g j := by
    simp only [b,tail_mul]
    linear_combination -(c.property (tail K z) g j)
  obtain ⟨u,hu⟩ := lift_edges (fun g => grad (b g)) (by
    intro g j
    rw [← grad_right,← grad_sub,← grad_add]
    have eq : ((fun z => b j (z*g)) - b (g*j)) + b g = fun _ => c.val g j := funext (hb g j)
    rw [eq,grad_const])
  obtain ⟨f,hf⟩ := pulled K (bd u) (by
    intro g i z
    have e := congrArg bd (hu g)
    rw [bd_sub,closed_grad,sub_eq_zero] at e
    rw [← bd_right,e])
  exact ⟨_,b,u,f,hb,hu,hf.symm,rfl⟩

end NonNormalTower.Ordinary
