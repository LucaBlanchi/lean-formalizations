module

public import Proofs.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup

@[expose] public noncomputable section

namespace ProfiniteFibres

open Filter Monoid

variable {B R Q A D : Type} [Group B] [Group R] [Group Q] [Group A] [Group D]

lemma freeze {ι : Type} (u : Ultrafilter ι) {F : Type} [Finite F] (f : ι → F) :
    ∃ t, ∀ᶠ i in (u : Filter ι), f i = t := by
  have hh : ∃ᶠ i in (u : Filter ι), ∃ t, f i = t := (Eventually.of_forall
    (fun i => ⟨f i,rfl⟩)).frequently
  obtain ⟨t,ht⟩ := frequently_exists.mp hh
  exact ⟨t, Ultrafilter.frequently_iff_eventually.mp ht⟩

namespace Input

variable (I : Input B R Q)

def Aligned {ι : Type} (s t : R) (u : Ultrafilter ι) (V : ι → B) :=
  ∀ (F : Type) [Group F] [Finite F] (η : Double R × Double R →* F),
    ∀ᶠ i in (u : Filter ι), ∀ b, η (I.pair t (twist (V i) b)) = η (I.pair s b)

abbrev Stages (R : Type) [Group R] := FiniteIndexNormalSubgroup (Double R × Double R)

lemma align (s t : R) : ∃ (u : Ultrafilter (Stages R)) (V : Stages R → B), I.Aligned s t u V := by
  have hv (K : Stages R) : ∃ v, ∀ b,
      (I.pair t (twist v b))⁻¹ * I.pair s b ∈ K.toSubgroup := by
    obtain ⟨v,hv⟩ := I.finite_match s t (QuotientGroup.mk' K.toSubgroup)
    exact ⟨v,fun b => QuotientGroup.eq.mp (hv b)⟩
  choose V hV using hv
  let k₀ : Stages R := FiniteIndexNormalSubgroup.ofSubgroup ⊤
  let : Nonempty (Stages R) := ⟨k₀⟩
  refine ⟨Ultrafilter.of atBot,V,?_⟩
  intro F _ _ η
  let K : Stages R := FiniteIndexNormalSubgroup.ofSubgroup η.ker
  apply Eventually.filter_mono (Ultrafilter.of_le atBot)
  filter_upwards [eventually_le_atBot K] with k hk b
  have h : (I.pair t (twist (V k) b))⁻¹ * I.pair s b ∈ η.ker := hk (hV k b)
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at h
  exact h

lemma aligned_symm {ι : Type} {s t : R} {u : Ultrafilter ι} {V : ι → B}
    (h : I.Aligned s t u V) : I.Aligned t s u (fun i => (V i)⁻¹) := by
  intro F _ _ η
  filter_upwards [h F η] with i hi b
  have he := hi (twist (V i)⁻¹ b)
  have hc : twist (V i) (twist (V i)⁻¹ b) = b := by
    exact DFunLike.congr_fun (show (twistHom (V i)).comp (twistHom (V i)⁻¹) = MonoidHom.id _
      by simpa using twice (V i)⁻¹) b
  rw [hc] at he
  exact he.symm

end Input
end ProfiniteFibres
