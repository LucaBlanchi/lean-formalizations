module

public import Proofs.Patch

@[expose] public section

namespace DenseSpectrum

open Set

variable {G X : Type} [Group G]

def Separates (G X : Type) [Group G] [MulAction G X] :=
  ∀ x y : X, x ≠ y → ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H),
    ∀ g, p g = 1 → g • x ≠ y

theorem separates_regular (G : Type) [Group G] [Group.ResiduallyFinite G] : Separates G G := by
  intro x y he
  have hn : y*x⁻¹ ≠ 1 := fun h => he (mul_inv_eq_one.mp h).symm
  obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (y*x⁻¹) hn
  refine ⟨G ⧸ N.toSubgroup,inferInstance,inferInstance,QuotientGroup.mk' N.toSubgroup,?_⟩
  intro g hg h
  change g*x=y at h
  apply hN
  rw [← h,mul_inv_cancel_right]
  exact (QuotientGroup.eq_one_iff _).mp hg

theorem cyclic_rf : Group.ResiduallyFinite Z := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0,0} ?_
  intro g hg
  have hn : g.toAdd ≠ 0 := by simpa using hg
  let m := g.toAdd.natAbs + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let p : Z →* Multiplicative (ZMod m) :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd : ZMod m)
      map_one' := by simp
      map_mul' := fun a b => by apply Multiplicative.toAdd.injective; simp }
  refine ⟨_,inferInstance,inferInstance,p,?_⟩
  intro h
  have he : (g.toAdd : ZMod m) = 0 := congrArg Multiplicative.toAdd h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd g.toAdd m).mp he
  have hh := Int.le_of_dvd (show (0:ℤ) < g.toAdd.natAbs by omega) (dvd_trans hd (by simp))
  unfold m at hh
  omega

theorem simultaneous {I : Type} {s : Set I} (hs : s.Finite) (P : I → G → Prop)
    (h : ∀ i ∈ s, ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H), ∀ g, p g = 1 → P i g) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H), ∀ i ∈ s, ∀ g, p g = 1 → P i g := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,1,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨H,hg,hf,p,hp⟩ := ih (fun j hj => h j (mem_insert_of_mem _ hj))
    obtain ⟨K,kg,kf,q,hq⟩ := h i (mem_insert _ _)
    refine ⟨H × K,inferInstance,inferInstance,p.prod q,?_⟩
    rintro j (rfl|hj) g h
    · exact hq g (congrArg Prod.snd h)
    · exact hp j hj g (congrArg Prod.fst h)

variable [MulAction G X]

theorem local_model (h : Separates G X) {s : Set X} (hs : s.Finite) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H),
      ∀ x ∈ s, ∀ y ∈ s, ∀ g, p g = 1 → g • x = y → x = y := by
  let P := fun i : X × X => fun g : G => g • i.1 = i.2 → i.1 = i.2
  have e (i) (_ : i ∈ s ×ˢ s) : ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H),
      ∀ g, p g = 1 → P i g := by
    by_cases hi : i.1 = i.2
    · exact ⟨Unit,inferInstance,inferInstance,1,fun _ _ _ => hi⟩
    obtain ⟨H,hg,hf,p,hp⟩ := h _ _ hi
    exact ⟨H,hg,hf,p,fun g hg h => absurd h (hp g hg)⟩
  obtain ⟨H,hg,hf,p,hp⟩ := simultaneous (hs.prod hs) P e
  exact ⟨H,hg,hf,p,fun x hx y hy => hp (x,y) ⟨hx,hy⟩⟩

end DenseSpectrum
