module
public import Proofs.Regular

@[expose] public section
noncomputable section
namespace WordTests
open Finset
variable {G : Type} [Group G] {r : ℕ}

def fixedSpace (p : Irrep G) (N : Normal G) : Subrepresentation p.ρ where
  toSubmodule := {
    carrier := {v | ∀ n : N.val, p.ρ n.val v = v}
    zero_mem' := fun _ => map_zero _
    add_mem' := fun ha hb n => by rw [map_add,ha n,hb n]
    smul_mem' := fun _ _ h n => by rw [map_smul,h n] }
  apply_mem_toSubmodule := by
    intro g v hv n
    let a : N.val := (MulAut.conjNormal g).symm n
    have e : n.val*g = g*a.val := by simp [a,MulAut.conjNormal_symm_apply,← mul_assoc]
    rw [← Module.End.mul_apply,← map_mul,e,map_mul,Module.End.mul_apply,hv a]

theorem fixed_zero (p : Irrep G) (N : Normal G) [Fintype N.val]
    (h : ¬∀ n : N.val, p.ρ n.val = 1) (v : p.V) :
    ∑ n : N.val, p.ρ n.val v = 0 := by
  have hb : fixedSpace p N = ⊥ := by
    refine (eq_bot_or_eq_top (fixedSpace p N)).resolve_right fun e => h ?_
    intro n
    apply LinearMap.ext
    intro w
    have m : w ∈ (fixedSpace p N).toSubmodule := by rw [e]; exact Submodule.mem_top
    exact m n
  have m : ∑ n : N.val, p.ρ n.val v ∈ (fixedSpace p N).toSubmodule := by
    intro a
    rw [map_sum]
    simpa only [Equiv.coe_mulLeft,Subgroup.coe_mul,map_mul,Module.End.mul_apply] using
      Equiv.sum_comp (Equiv.mulLeft a) (fun n : N.val => p.ρ n.val v)
  rw [hb] at m
  exact m

variable [Finite G]

theorem factor (p : Irrep G) :
    ∃ b : G → ℝ, b 1 = 1 ∧ ∀ N : Normal G, (¬∀ n : N.val, p.ρ n.val = 1) →
      ∀ x, avg (fun n : N.val => b (x*n.val)) = 0 := by
  let := rep_nontriv p.ρ
  obtain ⟨v,hv⟩ := exists_ne (0 : p.V)
  obtain ⟨l,hl,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule ℂ p.V) from hv)
  refine ⟨fun g => (l (p.ρ g v) / l v).re,?_,?_⟩
  · simp [div_self hl]
  intro N h x
  let := Fintype.ofFinite N.val
  rw [avg_sum]
  simp only [map_mul,Module.End.mul_apply,← Complex.re_sum,div_eq_mul_inv,← Finset.sum_mul,← map_sum,
    fixed_zero p N h v,map_zero,zero_mul,Complex.zero_re]

end WordTests
