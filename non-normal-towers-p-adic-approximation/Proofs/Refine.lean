module

public import Proofs.ProOpen

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
variable {p n : ℕ} [hp : Fact p.Prime]

def actionAt (H : Subgroup (CoprodI B)) (i : ι) : Motion (B i) (CoprodI B ⧸ H) :=
  (cosets H).comp CoprodI.of

def count (H : Subgroup (CoprodI B)) (i : ι) := Nat.card (Orbits (actionAt H i))

def cost (p : ℕ) (φ : ∀ i, Height (B i)) (H : Subgroup (CoprodI B)) (i : ι) (b : Bool) :=
  if _ : H.FiniteIndex then contribution p b (φ i) (actionAt H i) else 0

def factor (N : Subgroup (CoprodI B)) [N.Normal] (i : ι) : B i →* (CoprodI B ⧸ N) :=
  (QuotientGroup.mk' N).comp CoprodI.of

lemma normal_action (N : Subgroup (CoprodI B)) [N.Normal] (i : ι) :
    actionAt N i = base (factor N i) := by
  rw [actionAt, normal_cosets]; rfl

lemma select {X : Type} [Finite X] {r : ℕ} (hr : 0 < r) (hm : r < Nat.card X) :
    ∃ S : Set X, Nat.card S = r ∧ S.Nonempty ∧ Sᶜ.Nonempty := by
  let := Fintype.ofFinite X
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show r ≤ Finset.univ.card (α := X) by simpa [Nat.card_eq_fintype_card] using hm.le)
  let S := (↑s : Set X)
  have he : S.ncard = r := by simpa [S]
  refine ⟨S, he, (Set.ncard_pos).mp (he.symm ▸ hr), (Set.ncard_pos).mp ?_⟩
  have := Set.ncard_add_ncard_compl S
  omega

variable {N : Subgroup (CoprodI B)} [N.Normal]

lemma counting (N : Subgroup (CoprodI B)) [N.Normal] (i : ι) :
    count N i = Nat.card (Orbits (base (factor N i))) := by rw [count, normal_action]

lemma cost_normal (N : Subgroup (CoprodI B)) [N.Normal] (hn : Basic p N)
    (φ : ∀ i, Height (B i)) (i : ι) (b : Bool) :
    cost p φ N i b = unitPart p b (level p (φ i) (factor N i)) ^ count N i := by
  have := hn.finiteIndex
  rw [cost, dite_eq_left this, normal_action, contribution_base, counting]

theorem refinement [Nonempty ι] (hn : Basic p N)
    (φ : ∀ i, Height (B i)) (hφ : ∀ i, Function.Surjective (φ i)) (r : ι → ℕ)
    (hr : ∀ i, 0 < r i ∧ r i < count N i) :
    ∃ H : Subgroup (CoprodI B), IsOpenP p H ∧ H ≤ N ∧ H.relIndex N = p ∧ ¬H.Normal ∧
      ∀ i, count H i = lifts p (count N i) (r i) ∧
      ∀ b, cost p φ H i b =
        component p b (level p (φ i) (factor N i)) (count N i) (r i) := by
  have := hn.finiteIndex
  choose S hs hx hy using fun i => select (hr i).1 ((hr i).2.trans_eq (counting N i))
  let d : ∀ i, Decoration (B i) (CoprodI B ⧸ N) p := fun i =>
    ⟨factor N i, φ i, _, exact_level (hφ i) _ hn.quotient,S i⟩
  have mixed : ∃ i x y, (d i).orbit x ∈ (d i).chosen ∧ (d i).orbit y ∉ (d i).chosen := by
    let i := Classical.arbitrary ι
    obtain ⟨u,hu⟩ := hx i
    obtain ⟨v,hv⟩ := hy i
    exact ⟨i,u.out,v.out, by rw [Decoration.unpack]; exact hu,
      by rw [Decoration.unpack]; exact hv⟩
  let s : Sheet B p (CoprodI B ⧸ N) :=
    ⟨QuotientGroup.mk' N,QuotientGroup.mk'_surjective N,d,fun i => rfl,mixed⟩
  have he : s.π.ker = N := QuotientGroup.ker_mk' N
  have ho := s.isOpen hn.quotient
  refine ⟨s.stabilizer,ho,s.contained.trans_eq he,(congrArg s.stabilizer.relIndex he).symm.trans s.relative,s.not_normal,?_⟩
  have := open_index ho
  intro i
  let e : Respects (actionAt s.stabilizer i) (d i).lift :=
    (s.restrict i) ▸ s.transitive.restrict (CoprodI.of : B i →* _)
  constructor
  · rw [count, Nat.card_congr e.equiv, (d i).number, counting, ← hs i]
  · intro b
    rw [cost,dite_eq_left this,e.mass]
    change contribution p b (d i).φ (d i).lift = _
    rw [Decoration.mass, counting, ← hs i]

end NonNormalTower
