module
public import Proofs.Extension
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
@[expose] public section
noncomputable section
namespace Cheeger.Four
open Finset Classical
open scoped commutatorElement
variable {G : Type} [Group G]
open FreeGroup (of lift lift_apply_of)

theorem pull {s b : G} (f : G →* D.group) (u : f s = D.time) (v : f b = D.light)
    (g : Subgroup.closure ({s,b} : Set G) = ⊤) : Marked s b := by
  obtain ⟨i,j,h,k,l,m,_⟩ := D.marked
  rw [← u] at i
  rw [← v] at j
  rw [← u,← map_inv] at h
  rw [← v,← map_inv] at k
  rw [← u,← v] at l
  rw [← u,← v,← map_inv] at m
  exact ⟨fun e => i (by rw [e,map_one]),fun e => j (by rw [e,map_one]),
    fun e => h (congrArg f e),fun e => k (congrArg f e),
    fun e => l (congrArg f e),fun e => m (congrArg f e),g⟩

theorem example_four :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (s b : G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      Marked s b ∧ Marked (q s) (q b) ∧ Function.Surjective q ∧
      Nonempty (q.ker ≃* FreeGroup (Fin 4)) ∧ EdgeCheeger s b (1/3) ∧
      EdgeCheeger (q s) (q b) (1/3) := by
  obtain ⟨f,u,v⟩ := represent low_model
  have b : K ≤ f.ker := by
    have e : f.comp (eval t a) = 1 := by
      ext p : 1
      have c := D.exchange 0 3 (by simp [D])
      have h : Commute D.light (left D.time D.light 3) := by simpa [left,Code.unitMove] using c
      rw [MonoidHom.comp_apply,eval,lift_apply_of,map_loop,u,v,loop,MonoidHom.one_apply]
      exact commutatorElement_eq_one_iff_mul_comm.mpr ((h.pow_left _).pow_right _).eq
    rintro _ ⟨w,rfl⟩;exact DFunLike.congr_fun e w
  let q := QuotientGroup.mk' K
  let y := QuotientGroup.lift K f b
  have j : Subgroup.closure ({q t,q a} : Set (E ⧸ K)) = ⊤ := by
    have g := MonoidHom.map_closure q ({t,a} : Set E)
    rw [gen,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr
      (QuotientGroup.mk'_surjective K),Set.image_insert_eq,Set.image_singleton] at g
    exact g.symm
  have r : y (q t) = D.time := u
  have l : y (q a) = D.light := v
  refine ⟨E,E ⧸ K,inferInstance,inferInstance,t,a,q,inferInstance,
    Group.IsFinitelyPresented.quotient _ normalFinite,pull f u v gen,pull y r l j,
    QuotientGroup.mk'_surjective K,?_,sharp f u v comm,sharp y r l ?_⟩
  · have c : Fintype.card I = 2 := by decide
    let e := Fintype.equivOfCardEq (α:=J) (β:=Fin 4) (by simp [J,c])
    unfold q
    rw [QuotientGroup.ker_mk']
    exact ⟨(MonoidHom.ofInjective freeBasis).symm.trans (FreeGroup.freeGroupCongr e)⟩
  · change Commute (q a) (left (q t) (q a) 2)
    rw [← map_left]
    exact comm.map q
end Cheeger.Four
