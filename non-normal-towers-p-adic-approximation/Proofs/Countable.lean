module

public import Proofs.Depth
public import Mathlib.GroupTheory.Finiteness

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]

lemma finite_maps (G W : Type) [Group G] [Group.FG G] [Group W] [Finite W] :
    Finite (G →* W) := by
  obtain ⟨S,hs,h⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have := h.to_subtype
  exact Finite.of_injective (fun f : G →* W => fun g : S => f g)
    (fun _ _ he => MonoidHom.eq_of_eqOn_dense hs (fun g hg => congrFun he ⟨g,hg⟩))

lemma finite_actions (B : ι → Type) [∀ i, Group (B i)] [Finite ι] [∀ i, Group.FG (B i)]
    (n : ℕ) : Finite (Motion (CoprodI B) (Fin n)) := by
  have : ∀ i, Finite (B i →* Equiv.Perm (Fin n)) := fun i => finite_maps _ _
  exact CoprodI.lift.finite_iff.mp inferInstance

lemma all_basics (p : ℕ) [Fact p.Prime] (B : ι → Type) [∀ i, Group (B i)]
    [Finite ι] [∀ i, Group.FG (B i)] :
    ∃ f : ℕ → Subgroup (CoprodI B), ∀ N, Basic p N ↔ ∃ n, f n = N := by
  let S := {N : Subgroup (CoprodI B) | Basic p N}
  let T (n : ℕ) := Set.range fun α : Motion (CoprodI B) (Fin n) => α.ker
  have ht : (⋃ n, T n).Countable := by
    apply Set.countable_iUnion
    intro n
    have := finite_actions B n
    exact Set.countable_range _
  have hs : S.Countable := by
    apply ht.mono
    intro N hn
    change Basic p N at hn
    have := hn.1
    have := hn.finiteIndex
    let e := Finite.equivFin (CoprodI B ⧸ N)
    let α := e.permCongrHom.toMonoidHom.comp (cosets N)
    refine Set.mem_iUnion.mpr ⟨_, α, ?_⟩
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← e.permCongrHom.map_one, e.permCongrHom.injective.eq_iff, normal_cosets]
    constructor
    · intro h
      rw [← QuotientGroup.eq_one_iff]
      simpa using DFunLike.congr_fun h 1
    · intro h
      ext x
      simpa using h
  obtain ⟨f,hf⟩ := hs.exists_eq_range ⟨⊤,Basic.top p⟩
  exact ⟨f, fun N => Set.ext_iff.mp hf N⟩

end NonNormalTower
