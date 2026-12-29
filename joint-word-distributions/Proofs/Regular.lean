module
public import Proofs.Irrep
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace WordTests
open Finset
variable {G : Type} [Group G] {r : ℕ}

def reg (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g := {
    toFun := fun f x => f (x*g)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro v
    exact funext fun x => congrArg v (mul_assoc x g h).symm

variable [Finite G]

def space (T : Normal G → Prop) : Subrepresentation (reg G) where
  toSubmodule := {
    carrier := {v | ∀ N, T N → ∀ y, ∀ [Fintype N.val], ∑ n : N.val, v (n.val*y) = 0}
    zero_mem' := by intro N _ y _; simp
    add_mem' := by
      intro a b ha hb N hn y _
      simp only [Pi.add_apply,Finset.sum_add_distrib,ha N hn y,hb N hn y,add_zero]
    smul_mem' := by
      intro c a ha N hn y _
      simp only [Pi.smul_apply,← Finset.smul_sum,ha N hn y,smul_zero] }
  apply_mem_toSubmodule := by
    intro g v hv N hn y u
    change ∑ n : N.val, v (n.val*y*g) = 0
    simpa only [mul_assoc] using hv N hn (y*g)

theorem space_free (T : Normal G → Prop) : FixedFree (space T).toRepresentation T := by
  intro N hn v hv
  let := Fintype.ofFinite N.val
  apply Subtype.ext
  funext y
  have e : ∑ n : N.val, v.val (n.val*y) = 0 := v.property N hn y
  have c (n : N.val) : v.val (n.val*y) = v.val y := by
    let m : N.val := (MulAut.conjNormal y).symm n
    have eq : n.val*y = y*m.val := by simp [m,MulAut.conjNormal_symm_apply,← mul_assoc]
    rw [eq]
    exact congrFun (congrArg Subtype.val (hv m)) y
  simp only [c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_pos.ne')

theorem single_irrep (T : Normal G → Prop) (b : G → ℝ) (hb : b 1 ≠ 0)
    (hc : ∀ N, T N → ∀ y, avg (fun n : N.val => b (n.val*y)) = 0) :
    ∃ p : Irrep G, Detects T p := by
  have mem : (fun x => (b x : ℂ)) ∈ (space T).toSubmodule := by
    intro N hn y u
    have e : ∑ n : N.val, b (n.val*y) = 0 := by
      rw [← total_sum,total_avg,hc N hn y,mul_zero]
    simpa only [Complex.ofReal_sum,Complex.ofReal_zero] using congrArg Complex.ofReal e
  let := show Nontrivial (space T).toSubmodule from
    ⟨⟨_,mem⟩,0,fun e => hb (Complex.ofReal_eq_zero.mp (congrFun (congrArg Subtype.val e) 1))⟩
  exact has_irrep T _ _ (space T).toRepresentation rfl (space_free T)

theorem faithful (h : Visible r G) : FaithfulTuple r G := by
  obtain ⟨T,b,hb,hc,cover⟩ := slices h
  choose p hp using fun i => single_irrep (T i) (b i) (hb i) (hc i)
  refine ⟨p,?_⟩
  intro g hg
  let N : Normal G := ⟨Subgroup.normalClosure {g},inferInstance⟩
  have mem : g ∈ N.val := Subgroup.subset_normalClosure (Set.mem_singleton g)
  by_contra hn
  have ne : N ≠ ⊥ := fun e => hn (Subgroup.mem_bot.mp (show g ∈ (⊥ : Normal G).val from e ▸ mem))
  obtain ⟨i,hi⟩ := cover N ne
  have hle : N.val ≤ (p i).ρ.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hg i))
  exact hp i N hi (fun n => hle n.property)

end WordTests
