module

public import Proofs.Blocks
public import Proofs.Positive

@[expose] public noncomputable section

namespace TwoProfiles.Tests

variable {Q : Type} [Group Q] [Finite Q] {m : ℕ}

def SplitExtension (Q : Type) [Group Q] (m : ℕ) (G : Type) [Group G] :=
  ∃ (f : G →* Q) (s : Q →* G), Function.RightInverse s f ∧
    IsMulCommutative f.ker ∧ ∀ x : f.ker, x^m = 1

/-- Arbitrarily many pairwise nonisomorphic split extensions of the same
order fool any specified bound on both kinds of tests. -/
def Failures (Q : Type) [Group Q] (m : ℕ) :=
  ∀ n k : ℕ, ∃ (G : Fin (k+1) → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
    (∀ i, SplitExtension Q m (G i)) ∧ (∀ i j, i ≠ j → IsEmpty (G i ≃* G j)) ∧
    (∀ i j, Nat.card (G i) = Nat.card (G j)) ∧
    ∀ i j (T : Type) [Group T] [Finite T], Nat.card T ≤ n →
      hL (G i) T = hL (G j) T ∧ hR (G i) T = hR (G j) T

omit [Finite Q] in
lemma Failures.not_mixed (h : Failures Q m) : ¬ Mixed Q m := by
  rintro ⟨n,t⟩
  obtain ⟨G,_,_,he,hi,_,ht⟩ := h n 1
  have he' (i) : Extension Q m (G i) := by
    obtain ⟨f,s,hf,hc,hk⟩ := he i
    exact ⟨f,hf.surjective,hc,hk⟩
  obtain ⟨e⟩ := t (G 0) (G 1) (he' 0) (he' 1) (ht 0 1)
  exact (hi 0 1 (by decide)).false e

omit [Finite Q] in
lemma Act.split_extension {A : Act Q} (h : A.Killed m) : SplitExtension Q m A.Split := by
  let f : A.Split →* Q := SemidirectProduct.rightHom
  have key (x : f.ker) : x.val = SemidirectProduct.inl x.val.left := by
    exact SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp x.2)
  refine ⟨f,SemidirectProduct.inr,fun _ => rfl,IsMulCommutative.of_comm ?_,?_⟩
  · intro x y
    apply Subtype.ext
    change x.val * y.val = y.val * x.val
    rw [key x,key y,← map_mul,mul_comm,map_mul]
  · intro x
    apply Subtype.ext
    change x.val ^ m = 1
    rw [key x,← map_pow,h _,map_one]

namespace Block

def augmented (C : Act Q) (X : Block Q m) := Act.pi (pad C X.U)

omit [Finite Q] in
lemma kill_augmented {C : Act Q} (h : C.Killed m) (X : Block Q m) :
    (augmented C X).Killed m := by
  intro x
  funext i
  cases i with
  | none => exact h _
  | some i => exact X.killed i _

lemma Gap.noiso {C : Act Q} (h : C.Rigid) {X Y : Block Q m}
    (g : Gap (Nat.card C) X Y) :
    IsEmpty ((augmented C X).Split ≃* (augmented C Y).Split) := by
  constructor
  intro e
  obtain ⟨i,hi,he⟩ := g
  have hy : (Act.pi (pad C Y.U)).Rigid := Act.Rigid.pi none h
  obtain ⟨j,hj,hj'⟩ := hy.large_factor (U := pad C X.U) e (some i) (X.ind i)
  cases j with
  | none => exact (not_le_of_gt hi) hj
  | some j => exact he j (le_antisymm hj (hj' (Y.ind j)))

end Block

theorem negative (hm : m ≠ 0) (h : ¬Act.Bounded Q m) : Failures Q m := by
  intro n k
  obtain ⟨I,_,D,hD⟩ := FG.finite_list n
  obtain ⟨U,hu,_,hb,_⟩ := Block.many_modules h (Nat.card Q) 1
  let C := (U 0).regular
  have hr : C.Rigid := Act.rigid_regular (hb 0)
  obtain ⟨X,hx,he⟩ := Block.crowd D hm h (Nat.card C) k
  let W (i) := Block.augmented C (X i)
  have hw (i j) : measure D (W i) = measure D (W j) := by
    funext p
    unfold W Block.augmented
    rw [measure_pad,measure_pad,he i j]
  refine ⟨fun i => (W i).Split,fun _ => inferInstance,fun _ => inferInstance,?_,?_,?_,?_⟩
  · exact fun i => Act.split_extension (Block.kill_augmented (hu 0).regular (X i))
  · intro i j hij
    rcases hx i j hij with g|g
    · exact g.noiso hr
    · exact ⟨fun e => (g.noiso hr).false e.symm⟩
  · intro i j
    rw [SemidirectProduct.card,SemidirectProduct.card]
    exact congrArg (· * Nat.card Q) (congrFun (hw i j) none)
  · intro i j T _ _ ht
    obtain ⟨l,⟨e⟩⟩ := hD T ht
    obtain ⟨a,b⟩ := measure_eq D (hw i j) l
    exact ⟨(hL_congr (MulEquiv.refl _) e).trans
      (a.trans (hL_congr (MulEquiv.refl _) e.symm)),
      (hR_congr (MulEquiv.refl _) e).trans (b.trans (hR_congr (MulEquiv.refl _) e.symm))⟩

theorem mixed_iff (hm : m ≠ 0) : Mixed Q m ↔ Act.Bounded Q m :=
  ⟨fun h => Classical.byContradiction fun hn => (negative hm hn).not_mixed h,
    fun h => (positive hm h).1.left⟩

end TwoProfiles.Tests
