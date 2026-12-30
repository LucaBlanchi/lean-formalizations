module

public import Proofs.Congruent
public import Proofs.InvisibleShift
public import Mathlib.Basic.Countable.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter

variable {G : Type} [Group G]

lemma countable [h : Group.IsFinitelyPresented G] : Countable G := by
  obtain ⟨n,f,hf,_⟩ := h.out
  have : Countable (FreeGroup (Fin n)) := (show Function.Surjective (FreeGroup.mk (α:=Fin n))
    from fun w => by rcases w with ⟨l⟩; exact ⟨l,rfl⟩).countable
  exact hf.countable

lemma enumerate (G : Type) [Countable G] [Nonempty G] : ∃ f : ℕ → G, Function.Surjective f := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat G
  exact ⟨Function.invFun e,fun x => ⟨e x,Function.leftInverse_invFun he _⟩⟩

abbrev Test (G : Type) [Group G] := FiniteIndexNormalSubgroup G

def test (N : Test G) := QuotientGroup.mk' N.toSubgroup

lemma exponent (N : Test G) (x : G) : test N x ^ N.toSubgroup.index = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (N.toSubgroup.pow_index_mem _)

lemma witnesses [Countable G] [Group.ResiduallyFinite G]
    (f : ℕ → G →* G) (hf : separates f) :
    ∃ (k : ℕ → ℕ) (N : ℕ → Test G),
      (∀ i, ∀ᶠ j in atTop, ∀ x, test (N i) x ^ k j = test (N i) x ^ k i) ∧
      ∀ g : G, g ≠ 1 → ∃ i, test (N i) (f (k i) g) ≠ 1 := by
  obtain ⟨w,hw⟩ := enumerate G
  have aux (i n : ℕ) : ∃ N : Test G, f n (w i) ≠ 1 → test N (f n (w i)) ≠ 1 := by
    by_cases h : f n (w i) = 1
    · exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤,fun hh => (hh h).elim⟩
    obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ h
    exact ⟨N,fun _ e => hN ((QuotientGroup.eq_one_iff _).mp e)⟩
  choose L hL using aux
  let M (i n : ℕ) := (L i n).toSubgroup.index
  let R (i n : ℕ) := w i ≠ 1 → f n (w i) ≠ 1
  have hr (i) : ∀ᶠ n in atTop, R i n := by
    by_cases h : w i = 1
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    exact (hf _ h).mono fun _ e _ => e
  obtain ⟨k,hk,h⟩ := congruent M (fun _ _ => Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) R hr
  refine ⟨k,fun i => L i (k i),?_,?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop i] with j hj x
    obtain ⟨t,ht⟩ := h i j hj
    rw [ht,pow_add,pow_mul,show test _ x ^ M i (k i) = 1 from exponent (L i (k i)) x,one_pow,mul_one]
  intro g hg
  obtain ⟨i,rfl⟩ := hw g
  exact ⟨i,hL i _ (hk i hg)⟩

end ProfiniteFibres.Tower
