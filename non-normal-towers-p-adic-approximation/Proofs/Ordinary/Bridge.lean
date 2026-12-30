module
public import Proofs.Ordinary.Bar
public import Proofs.Ordinary.Exact

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]
variable {K : Subgroup (GroupAt p)} {c d : cycles K R} {s t : Cells2 K R}

/-- The two comparison zigzags use arbitrary choices of primitives. -/
def Link (c : cycles K R) (t : Cells2 K R) :=
  ∃ (b : K → GroupAt p → R) (u : Edges p R) (f : Down K R),
    (∀ g h : K, ∀ z, b h (z*g) - b (g*h) z + b g z = c.val g h) ∧
    (∀ g : K, right g u - u = grad (b g)) ∧ bd u = pull K f ∧ q K f = t

lemma Link.sub (e : Link c t) (e' : Link d s) : Link (c-d) (t-s) := by
  obtain ⟨b,u,f,h,h',w,rfl⟩ := e
  obtain ⟨a,v,f',k,k',z,rfl⟩ := e'
  refine ⟨b-a,u-v,f-f',?_,?_,by rw [bd_sub,w,z];rfl,map_sub _ _ _⟩
  · intro g j x
    change (b j (x*g)-a j (x*g)) - (b (g*j) x-a (g*j) x) + (b g x-a g x) =
      c.val g j - d.val g j
    rw [← h g j x,← k g j x]
    ring
  · intro g
    rw [right_sub,sub_sub_sub_comm, h',k',Pi.sub_apply,grad_sub]

lemma Link.scale (e : Link c t) (r : R) : Link (r • c) (r • t) := by
  obtain ⟨b,u,f,h,h',w,rfl⟩ := e
  refine ⟨r • b,r • u,r • f,?_,?_,by rw [bd_scale,w];rfl,map_smul _ _ _⟩
  · intro g j x
    change r*b j (x*g) - r*b (g*j) x + r*b g x = r*c.val g j
    rw [← h g j x]; ring
  · intro g
    change r • right g u - r • u = grad (r • b g)
    rw [← smul_sub,h',grad_scale]

lemma Link.zero (e : Link c t) (hc : c ∈ LinearMap.range (cob K R)) : t = 0 := by
  obtain ⟨a,rfl⟩ := hc
  obtain ⟨b,u,f,h,h',w,rfl⟩ := e
  obtain ⟨v,hv⟩ := potential K (fun g z => b g z - a g) (by
    intro g j x
    have eq : b j (x*g) - b (g*j) x + b g x = a j - a (g*j) + a g := h g j x
    linear_combination eq)
  refine edge_exact K (u-grad v) (fun g => ?_) f ?_
  · rw [right_sub,← grad_right,← sub_eq_zero,sub_sub_sub_comm,h',← grad_sub]
    have eq : (fun z => v (z*g)) - v = b g - (fun _ => a g) := funext (hv g)
    rw [eq,grad_sub,grad_const,sub_zero,sub_self]
  · rw [bd_sub,closed_grad,sub_zero,w]

lemma Link.unique (h : Link c t) (e : Link c s) : t = s := by
  apply sub_eq_zero.mp
  apply (h.sub e).zero
  rw [sub_self]
  exact Submodule.zero_mem _

lemma from_cells (f : Down K R) (hf : q K f = 0) :
    ∃ v : Edges p R, (∀ g : K, right g v = v) ∧ bd v = pull K f := by
  have he (i : Roles p) : f i ∈ LinearMap.range (coB R (A := magnitude p i) (actionAt K i)) :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun hf i)
  choose e he using he
  refine ⟨fun i => (fun z => (e i).1 ↑z,fun z => (e i).2 ↑z),?_,?_⟩
  · intro g
    have eq (z : GroupAt p) : (↑(z*g) : GroupAt p ⧸ K) = ↑z := by
      symm
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact g.property
    funext i; apply Prod.ext <;> funext z <;> simp only [right,eq]
  · funext i z
    exact congrFun (he i) ↑z

end NonNormalTower.Ordinary
