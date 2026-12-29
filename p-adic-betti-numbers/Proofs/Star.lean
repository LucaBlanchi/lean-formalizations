module

public import Proofs.Attract
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public noncomputable section

namespace PadicBetti.Power

structure Star (I A B G : Type) [Group B] [Group G] where
  P : Pattern I A
  V : B
  branch : I → B →* FreeGroup A
  mono : ∀ i, Function.Injective (branch i)
  edge : ∀ i, branch i V = P.W i
  hub : FreeGroup A →* G
  leaf : I → B →* G
  common : ∀ i, leaf i V = hub (P.W i)

namespace Star

variable {I A B G : Type} [Group B] [Group G]

def Off {D : Type} [Group D] (w x : D) : Prop := ∀ n : ℤ, w^n ≠ x

variable (S : Star I A B G)

inductive Tail : I → G → Prop where
  | last (i : I) (a : FreeGroup A) : Tail i (S.hub a)
  | step (i j : I) (a : FreeGroup A) (b : B) (x : G)
      (ha : i = j → Off (S.P.W i) a) (hb : Off S.V b) (hx : Tail j x) :
      Tail i (S.hub a * (S.leaf j b * x))

def Shape (x : G) : Prop :=
  (∃ a, x = S.hub a) ∨ ∃ a i b t,
    x = S.hub a * (S.leaf i b * t) ∧ Off S.V b ∧ S.Tail i t

lemma one : S.Shape 1 := Or.inl ⟨1,(map_one _).symm⟩

lemma shape_of_tail {i : I} {x : G} (h : S.Tail i x) : S.Shape x := by
  cases h with
  | last i a => exact .inl ⟨a,rfl⟩
  | step i j a b t _ hb ht => exact .inr ⟨a,j,b,t,rfl,hb,ht⟩

lemma hub_shape (a : FreeGroup A) {x : G} (h : S.Shape x) : S.Shape (S.hub a*x) := by
  rcases h with ⟨c,rfl⟩ | ⟨c,i,b,t,rfl,hb,ht⟩
  · exact .inl ⟨a*c,(map_mul _ _ _).symm⟩
  · exact .inr ⟨a*c,i,b,t,by rw [map_mul,mul_assoc],hb,ht⟩

lemma simple_leaf (i : I) (b : B) {x : G} (h : S.Tail i x) : S.Shape (S.leaf i b*x) := by
  by_cases hh : Off S.V b
  · exact .inr ⟨1,i,b,x,by rw [map_one,one_mul],hh,h⟩
  unfold Off at hh
  push Not at hh; obtain ⟨n,rfl⟩ := hh
  rw [map_zpow,S.common,← map_zpow]
  exact S.hub_shape _ (S.shape_of_tail h)

lemma leaf_shape (i : I) (b : B) {x : G} (h : S.Shape x) : S.Shape (S.leaf i b*x) := by
  rcases h with ⟨a,rfl⟩ | ⟨a,j,c,t,rfl,hc,ht⟩
  · exact S.simple_leaf _ _ (.last _ _)
  by_cases hh : i = j → Off (S.P.W i) a
  · exact S.simple_leaf _ _ (.step _ _ _ _ _ hh hc ht)
  unfold Off at hh; push Not at hh
  obtain ⟨rfl,k,rfl⟩ := hh
  rw [map_zpow,← S.common,← map_zpow,← mul_assoc,← map_mul,← mul_assoc,← map_mul]
  exact S.simple_leaf _ _ ht

def generated : Prop :=
  Subgroup.closure (Set.range S.hub ∪ ⋃ i, Set.range (S.leaf i)) = ⊤

lemma shape (hg : S.generated) (x : G) : S.Shape x := by
  let R := Set.range S.hub ∪ ⋃ i, Set.range (S.leaf i)
  have he : x ∈ Subgroup.closure R := by rw [show Subgroup.closure R = ⊤ from hg]; trivial
  have hh (g : G) (h : g ∈ R) (y : G) : S.Shape y → S.Shape (g*y) := by
    rcases h with ⟨a,rfl⟩|h
    · exact S.hub_shape a
    obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp h
    exact S.leaf_shape i b
  have hi : (∀ y, S.Shape y → S.Shape (x*y)) ∧ ∀ y, S.Shape y → S.Shape (x⁻¹*y) := by
    induction he using Subgroup.closure_induction with
    | mem g h =>
      refine ⟨hh g h,hh _ ?_⟩
      rcases h with ⟨a,rfl⟩|h
      · exact .inl ⟨a⁻¹,map_inv _ _⟩
      obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp h
      exact .inr (Set.mem_iUnion.mpr ⟨i,b⁻¹,map_inv _ _⟩)
    | one => simp
    | mul a b _ _ ha hb =>
      simp only [mul_assoc,mul_inv_rev]
      exact ⟨fun y h => ha.1 _ (hb.1 y h),fun y h => hb.2 _ (ha.2 y h)⟩
    | inv a _ ha => rw [inv_inv]; exact ha.symm
  simpa using hi.1 1 S.one

end Star
end PadicBetti.Power
