module
public import Proofs.Bands.Glue
public import Proofs.Central
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Function
universe u

variable {B L : Type u} [Group B] [Group L]

namespace Central
variable (C : Central L B)

def half (p : Dual B) : Dual C.Vertex :=
  (1/2 : ℝ) • (p.comp (push C.left) - p.comp (push C.right))

theorem half_qm {d : ℝ} {p : Dual B} (hp : QM d p) : QM d (C.half p) := by
  let f := p.comp (push C.left)
  let g := p.comp (push C.right)
  have hf : QM d f := hp.pull _
  have hg : QM d g := hp.pull _
  change QM d ((1/2 : ℝ) • (f - g))
  constructor
  · intro x n
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,hf.power,hg.power,smul_eq_mul]
    ring
  · intro x y
    simp [hf.conj,hg.conj]
  · intro x y
    have := abs_le.mp (hf.defect x y)
    have h := abs_le.mp (hg.defect x y)
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,abs_le]
    constructor <;> linarith

theorem half_edge (p : Dual B) : (C.half p).comp (push C.edge) = 0 := by
  apply dual_ext
  intro b
  simp [half]

end Central

variable {D E J : Type u} [Group D] [Group E] [Group J]

/-- Lifting property of a superperfect group used in the diagonal argument. -/
def Lifts (E : Type u) [Group E] := ∀ {L B : Type u} [Group L] [Group B]
    (C : Central L B) (f : E →* B), ∃ g : E →* L, C.π.comp g = f

variable (i : E →* D) (j : DoubleFree D →* J) (C : Central L (DoubleFree D))

theorem diagonal_control (hi : Injective i) (hi' : Preserves i)
    (hj : Injective j) (lift : Lifts E) :
    ∃ k : E →* Amalgam j C.edge, Injective k ∧
      ∀ d : ℝ, 0 ≤ d → ∀ q : Dual E, QM d q → ∃ p, QM d p ∧ p.comp (push k) = q ∧
        p.comp (push (first j C.edge)) = 0 := by
  obtain ⟨s₁,h₁⟩ := lift C (in₁.comp i)
  obtain ⟨s₂,h₂⟩ := lift C (in₂.comp i)
  let e := C.pair.comp (s₁.prod s₂)
  have el (x) : C.left (e x) = in₁ (i x) := DFunLike.congr_fun h₁ x
  have er (x) : C.right (e x) = in₂ (i x) := DFunLike.congr_fun h₂ x
  have inj : Injective e := by
    intro x y h
    apply hi
    apply in₁_injective
    rw [← el,← el,h]
  let a := second j C.edge
  have ha : Injective a := second_injective _ _ hj C.edge_injective
  refine ⟨a.comp e,ha.comp inj,?_⟩
  intro d hd q hq
  obtain ⟨p,hp,rfl⟩ := hi' d hd q hq
  obtain ⟨t,ht,ht₁,ht₂⟩ := Bands.exact_gluing
    (l := unitMap (D := D)) (r := unitMap (D := D))
    (injective_of_subsingleton _) (injective_of_subsingleton _) d hd p (-p) hp hp.neg (by
      apply dual_ext
      intro x
      simp [unitMap,hp.one])
  obtain ⟨v,hv,zero,he⟩ := Bands.exact_gluing hj C.edge_injective d hd 0 (C.half t)
    (QM.zero hd) (C.half_qm ht) (by rw [C.half_edge]; rfl)
  refine ⟨v,hv,?_,zero⟩
  rw [push_comp,← LinearMap.comp_assoc]
  change v.comp (push (second j C.edge)) = C.half t at he
  unfold a
  rw [he]
  apply dual_ext
  intro x
  have hl : t (atom (in₁ (i x))) = p (atom (i x)) := by
    simpa [in₁] using DFunLike.congr_fun ht₁ (atom (i x))
  have hr : t (atom (in₂ (i x))) = -p (atom (i x)) := by
    simpa [in₂] using DFunLike.congr_fun ht₂ (atom (i x))
  simp [Central.half,el,er,hl,hr]
  ring

theorem diagonal_extension (hi : Injective i) (hi' : Preserves i)
    (hj : Injective j) (lift : Lifts E) :
    ∃ k : E →* Amalgam j C.edge, Injective k ∧ Preserves k := by
  obtain ⟨k,hk,h⟩ := diagonal_control i j C hi hi' hj lift
  refine ⟨k,hk,?_⟩
  intro d hd q hq
  obtain ⟨p,hp,e,_⟩ := h d hd q hq
  exact ⟨p,hp,e⟩

end DiagonalAmalgam
