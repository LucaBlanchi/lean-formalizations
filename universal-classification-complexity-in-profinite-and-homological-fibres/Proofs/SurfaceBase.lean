module

public import Proofs.Polygon

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

variable {G D : Type} [Group G] [Group D]

lemma hopfian [Group.FG G] [Group.ResiduallyFinite G]
    (p : G →* G) (hp : Function.Surjective p) : Function.Injective p := by
  intro x y he
  by_contra h
  obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (x * y⁻¹)
    (mt mul_inv_eq_one.mp h)
  let f := QuotientGroup.mk' K.toSubgroup
  have := finite_probes G (G ⧸ K.toSubgroup)
  let t (r : G →* G ⧸ K.toSubgroup) := r.comp p
  have ht : Function.Injective t := by
    intro r s e
    ext z
    obtain ⟨a,rfl⟩ := hp z
    exact DFunLike.congr_fun e a
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective ht f
  apply hK
  apply (QuotientGroup.eq_one_iff _).mp
  change f (x*y⁻¹) = 1
  rw [← hr]
  simp [t,he]

lemma radical_image (hd : TrivialRadical D) (p : G →* D) (hp : Function.Surjective p)
    (K : Subgroup G) [K.FiniteIndex] (g : G) (hg : g ∈ K)
    (h : ∀ x ∈ K, g * (x*g*x⁻¹) = (x*g*x⁻¹) * g) : p g = 1 := by
  have := Subgroup.FiniteIndex.map_of_surjective K hp
  apply hd (K.map p) _ ⟨g,hg,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [map_mul,map_inv] using congrArg p (h x hx)

variable {Y : Type}

abbrev Closed (l : List Y) := Joined (rim l)

lemma radical [Nonempty Y] (l : List Y) (hl : l.Nodup) (hne : l ≠ []) :
    TrivialRadical (Closed l) := by
  have := free_infinite Y
  obtain ⟨d⟩ := boundary l hl hne
  intro K _ g hg h
  by_contra hn
  obtain ⟨n,hs⟩ := separates d g hn
  let e := (free_equiv Y).symm
  have hh := radical_image (double_radical _) (e.toMonoidHom.comp (fold d n))
    (e.surjective.comp (fold_onto d n)) K g hg h
  exact hs (e.injective (hh.trans (map_one e).symm))

lemma residual (l : List Y) (hl : l.Nodup) (hne : l ≠ []) :
    Group.ResiduallyFinite (Closed l) := by
  have := residual_free (Y ⊕ Y)
  obtain ⟨d⟩ := boundary l hl hne
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨n,h⟩ := separates d x hx
  obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ h
  exact ⟨_,_,inferInstance,(QuotientGroup.mk' K.toSubgroup).comp (fold d n),
    fun he => hK ((QuotientGroup.eq_one_iff _).mp he)⟩

lemma torsion (l : List Y) (hl : l.Nodup) (hne : l ≠ []) :
    NoTorsion (Closed l) := by
  obtain ⟨d⟩ := boundary l hl hne
  intro x m hm he
  by_contra h
  obtain ⟨n,hs⟩ := separates d x h
  apply hs
  apply pow_left_injective hm
  dsimp only
  rw [← map_pow,he,map_one,one_pow]

lemma fp [Finite Y] (l : List Y) : Group.IsFinitelyPresented (Closed l) := by
  unfold Closed Joined
  infer_instance

end ProfiniteFibres.Surface
