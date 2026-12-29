module
public import Proofs.Schur
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

open Representation
variable {k U : Type} [Field k] [IsAlgClosed k] [AddCommGroup U] [Module k U]
  [FiniteDimensional k U] (ρ : Representation k (D.G d) U) [ρ.IsIrreducible]

theorem vanish (h : ¬∀ w, ρ (low D d w) = 1) {x : D.G d} (hx : x.π ≠ 0) :
    LinearMap.trace k U (ρ x) = 0 := by
  obtain ⟨w,hw⟩ := not_forall.mp h
  obtain ⟨a,ha⟩ := central_scalar ρ (small p w)
  have hn : a ≠ 1 := fun he => hw (by rw [low,ha,he,one_smul])
  obtain ⟨y,hy⟩ := b_prim hx (small p w)
  have he : x*y*x⁻¹ = cen D d (small p w) * y := by rw [← hy,inv_mul_cancel_right]
  have hx' : cen D d (small p w) * (y*x*y⁻¹) = x := by
    rw [← mul_assoc,← mul_assoc,← he,inv_mul_cancel_right,mul_inv_cancel_right]
  have ht : LinearMap.trace k U (ρ x) = a * LinearMap.trace k U (ρ x) := calc
    _ = LinearMap.trace k U (ρ (cen D d (small p w) * (y*x*y⁻¹))) := congrArg _ (congrArg ρ hx'.symm)
    _ = _ := by
      rw [map_mul,ha,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,map_mul,
        LinearMap.trace_mul_comm,← map_mul,← mul_assoc,inv_mul_cancel,one_mul]
  exact (mul_eq_zero.mp (show (a-1)*LinearMap.trace k U (ρ x) = 0 by
    rw [sub_mul,one_mul,← ht,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem rep_move (e : K) :
    ∃ S : EndK p K, (∀ x y, ρ (cen D d (D.err e d S x y)) = 1) ∧
      ∀ x : D.G e, LinearMap.trace k U (ρ (move D e d S 0 x)) =
        LinearMap.trace k U (ρ (changeLift D e d x)) := by
  by_cases h : ∀ w, ρ (low D d w) = 1
  · refine ⟨0,fun _ _ => h _,fun x => ?_⟩
    rw [show move D e d 0 0 x = changeLift D e d x by ext1 <;> simp [shear]]
  obtain ⟨w,hw,hw'⟩ := low_inter (kernel_nontrivial ρ)
  obtain ⟨S,hS⟩ := fix_line D e d hw
  refine ⟨S,?_,?_⟩
  · intro x y
    obtain ⟨a,ha⟩ := hS x y
    rw [ha]; exact line_mem hw' _
  · intro x
    by_cases hx : x.π = 0
    · rw [mv_P S 0 rfl hx]
    rw [vanish ρ h (by rwa [mv_π]),vanish ρ h (by rwa [cl_π])]

theorem chars (e : K) :
    ∃ σ : Representation k (D.G e) U, σ.IsIrreducible ∧
      ∀ x, LinearMap.trace k U (ρ x) = LinearMap.trace k U (σ (changeLift D d e x)) := by
  obtain ⟨S,hS,h⟩ := rep_move ρ e
  let F := move D e d S 0
  let σ : Representation k (D.G e) U :=
    { toFun := fun x => ρ (F x)
      map_one' := by rw [show F 1 = 1 from mv_P S 0 rfl π_one,map_one]
      map_mul' := fun x y => by
        conv_rhs => rw [← map_mul ρ,show F x * F y = _ from mv_err S x y,map_mul ρ,hS,mul_one] }
  have hn : Nontrivial U := by
    by_contra! h
    have eq : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      ext x; simp [Subsingleton.elim x 0]
    exact bot_ne_top eq
  have ht : Nontrivial (Subrepresentation σ) :=
    ⟨⊥,⊤,fun he => bot_ne_top (α := Submodule k U) (congrArg Subrepresentation.toSubmodule he)⟩
  refine ⟨σ,⟨fun A => ?_⟩,fun x => (h (changeLift D d e x)).symm⟩
  let B : Subrepresentation ρ :=
    { toSubmodule := A.toSubmodule
      apply_mem_toSubmodule := by
        intro g
        obtain ⟨x,rfl⟩ := F.surjective g
        exact A.apply_mem_toSubmodule x }
  rcases eq_bot_or_eq_top B with hb|hb
  · exact Or.inl (Subrepresentation.toSubmodule_injective (congrArg (fun T : Subrepresentation ρ => T.toSubmodule) hb))
  exact Or.inr (Subrepresentation.toSubmodule_injective (congrArg (fun T : Subrepresentation ρ => T.toSubmodule) hb))

