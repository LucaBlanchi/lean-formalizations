module

public import Proofs.TwistStable

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
def dual {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M)
    (N : Type) [AddCommGroup N] : Act G (M →+ N) where
  toFun g := AddMonoidHom.mk' (fun f => f.comp (ρ g⁻¹)) (fun _ _ => rfl)
  map_one' := by simp only [inv_one,map_one]; rfl
  map_mul' g h := by simp only [mul_inv_rev,map_mul]; rfl
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}

abbrev Circle := AddCircle (1:ℚ)

lemma dual_code [AddGroup.FG M] (ρ : Act G M) : Nonempty (Code (dual ρ Circle)) := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let f : Module.End ℤ M →+ ((M →+ Circle) →+ (M →+ Circle)) :=
    AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun x => x.comp b.toAddMonoidHom)
      (fun _ _ => rfl)) (by
        intro a b; ext x m
        exact map_add x (a m) (b m))
  exact ⟨{ W := Module.End ℤ M, X := M →+ Circle, f := f, b := AddMonoidHom.id _,
           onto := Function.surjective_id, spans := fun g => ⟨(op ρ g⁻¹).toIntLinearMap,fun _ => rfl⟩ }⟩

lemma dual_match {x : G} {y : D} (h : ρ x = θ y) : dual ρ N x = dual θ N y := by
  have hh : ρ x⁻¹ = θ y⁻¹ := by
    calc
      _ = ρ x⁻¹ * (θ y * θ y⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  apply AddMonoidHom.ext; intro z
  change z.comp (ρ x⁻¹) = z.comp (θ y⁻¹)
  rw [hh]

lemma dual_one {x : G} (h : ρ x = 1) : dual ρ N x = 1 :=
  (dual_match (θ:=ρ) (x:=x) (y:=1) (N:=N) (h.trans (map_one ρ).symm)).trans (map_one _)

lemma dual_comp (θ : Act D M) (p : G →* D) : dual (θ.comp p) N = (dual θ N).comp p := by
  apply MonoidHom.ext
  intro x; exact dual_match rfl

end ProfiniteFibres.Ordinary.Twisted
