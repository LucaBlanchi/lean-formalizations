module

public import Proofs.FoxPush
public import Proofs.Amalgam

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Classical
variable {K H Q A I : Type} [Field K] [Group H] [Group Q]

lemma image_balance {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [Module.Finite K V]
    (d : U →ₗ[K] V) (s : V →ₗ[K] W) (h : LinearMap.ker s ≤ LinearMap.range d) :
    Module.finrank K (LinearMap.range (s.comp d)) + Module.finrank K (LinearMap.ker s) =
      Module.finrank K (LinearMap.range d) := by
  have H := (s.comp (LinearMap.range d).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at H
  rwa [LinearMap.range_comp]

variable (e : I → FreeGroup A) (ρ : Γ e →* H)

lemma inject_leaves (d : I → Fin 4 → H → K) (i : I) :
    jac K (marking (rel e) ρ) (rel e) (Sum.elim (fun _ => 0) (fun z => d z.1 z.2)) i =
      -pencil K (fun j => ρ (leaf e i (FreeGroup.of j))) (d i) := by
  let σ := marking (rel e) ρ
  let η := evaluate σ (Sum.elim (fun _ => 0) (fun z => d z.1 z.2))
  let τ := (fun j => ρ (leaf e i (FreeGroup.of j)))
  have hh : η.comp hIn = evaluate (σ ∘ Sum.inl) 0 := by
    ext a : 1
    rw [MonoidHom.comp_apply,hIn,FreeGroup.map.of,evaluate_of]; exact evaluate_of _ _ _ |>.symm
  have hl : η.comp (lIn i) = evaluate τ (d i) := by
    ext j : 1
    rw [MonoidHom.comp_apply,lIn,FreeGroup.map.of,evaluate_of]; exact evaluate_of _ _ _ |>.symm
  have hb : (η (rel e i)).base = 1 := by
    rw [show (η (rel e i)).base = FreeGroup.lift (marking (rel e) ρ) (rel e i) from
        evaluation _ _ _,from_marks,MonoidHom.comp_apply,
      PresentedGroup.one_of_mem (Set.mem_range_self _),map_one]
  rw [rel,map_mul,map_inv,Lift.base_mul,Lift.base_inv] at hb
  change (η (rel e i)).fibre = -(evaluate τ (d i) V).fibre
  funext x
  rw [rel,map_mul,map_inv,Lift.fibre_mul,Lift.fibre_inv,Pi.neg_apply,mul_assoc,hb,mul_one,
    ← MonoidHom.comp_apply,hh,← MonoidHom.comp_apply η (lIn i),hl,fibre_zero,Pi.zero_apply,zero_add]

variable [Fintype H] (π : H →* Q) (hπ : Function.Surjective π)
  [NeZero (Fintype.card π.ker : K)]

lemma remove_leaves (h : ∀ i, π.ker ≤ (ρ.comp (leaf e i)).range) :
    LinearMap.ker (projectAll π hπ K I) ≤ LinearMap.range (jac K (marking (rel e) ρ) (rel e)) := by
  intro f hf
  have E (i : I) :
      -f i ∈ LinearMap.range (pencil K (fun j => ρ (leaf e i (FreeGroup.of j)))) := by
    have H : FreeGroup.lift (fun j => ρ (leaf e i (FreeGroup.of j))) = ρ.comp (leaf e i) := by
      ext j : 1; rw [FreeGroup.lift_apply_of]; rfl
    apply pencil_span π hπ _ (by rw [H]; exact h i)
    rw [map_neg,neg_eq_zero]
    exact congrFun (LinearMap.mem_ker.mp hf) i
  choose d hd using E
  refine ⟨Sum.elim (fun _ => 0) (fun z => d z.1 z.2),?_⟩
  funext i
  rw [inject_leaves,hd,neg_neg]

lemma size (K X Y : Type) [Field K] [Fintype X] [Fintype Y] :
    Module.finrank K (X → Y → K) = Fintype.card X * Fintype.card Y := by
  rw [Module.finrank_pi_fintype]
  simp

include hπ in
lemma price [Fintype I] [Fintype Q] (h : ∀ i, π.ker ≤ (ρ.comp (leaf e i)).range) :
    Module.finrank K (LinearMap.range (jac K (π ∘ marking (rel e) ρ) (rel e))) +
        Fintype.card I * Fintype.card H =
      Module.finrank K (LinearMap.range (jac K (marking (rel e) ρ) (rel e))) +
        Fintype.card I * Fintype.card Q := by
  let S := projectAll π hπ K I
  let J := jac K (marking (rel e) ρ) (rel e)
  let L := jac K (π ∘ marking (rel e) ρ) (rel e)
  have he : S.comp J = L.comp (projectAll π hπ K _) := LinearMap.ext (jac_push π hπ _ _)
  have H₁ := image_balance J S (remove_leaves e ρ π hπ h)
  rw [he,LinearMap.range_comp,LinearMap.range_eq_top.mpr (project_onto π hπ _),
    Submodule.map_top] at H₁
  have H₂ := S.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (project_onto π hπ _),finrank_top,size,size] at H₂
  change Module.finrank K L.range + _ = Module.finrank K J.range + _
  omega

end PadicBetti.Power
