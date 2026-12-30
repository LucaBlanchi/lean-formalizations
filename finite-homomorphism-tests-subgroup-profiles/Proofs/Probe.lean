module

public import Proofs.Rigid
public import Proofs.Pigeon

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Finset Classical

variable {Q I ι : Type} [Group Q] [Finite Q] [Fintype I] [Fintype ι]
    {m : ℕ} (D : I → FG) {A B : Act Q}

abbrev Probe (Q : Type) [Group Q] {I : Type} (D : I → FG) :=
  Option (Σ i, ((D i →* Q) ⊕ ((Q →* D i) × Ab (D i))))

def measure (A : Act Q) : Probe Q D → ℕ
  | none => Nat.card A
  | some ⟨_, .inl r⟩ => A.left r
  | some ⟨_, .inr (r,B)⟩ => A.right r B

omit [Fintype I] [Finite Q] in
lemma smooth_measure (h : A.Killed m) (p : Probe Q D) :
    Smooth m (measure D A p) := by
  rcases p with _|⟨i,r|⟨r,B⟩⟩
  · exact smooth_of_killed h
  · exact A.left_smooth r h
  · exact A.right_smooth r B h

omit [Fintype I] [Finite Q] in
lemma measure_pi (U : ι → Act Q) (p : Probe Q D) :
    measure D (Act.pi U) p = ∏ i, measure D (U i) p := by
  rcases p with _|⟨i,r|⟨r,B⟩⟩
  · exact Nat.card_pi (β := fun i => (U i).M)
  · exact Act.left_pi r U
  · exact Act.right_pi r B U

omit [Fintype I] in
lemma measure_eq (he : measure D A = measure D B) (i : I) :
    hL A.Split (D i) = hL B.Split (D i) ∧ hR A.Split (D i) = hR B.Split (D i) := by
  let _ := Fintype.ofFinite (D i →* Q)
  let _ := Fintype.ofFinite (Q →* D i)
  let _ := Fintype.ofFinite (Ab (D i))
  constructor
  · rw [Act.left_count,Act.left_count]
    exact sum_congr rfl fun r _ => congrFun he (some ⟨i,.inl r⟩)
  · rw [hR,hR,card_sum (A.image (T := D i)),card_sum (B.image (T := D i))]
    apply sum_congr rfl
    intro S _
    apply exact_counts (A.image (T := D i)) (B.image (T := D i))
    intro C
    rw [show Nat.card {x // A.image x ≤ C} = _ from A.right_count C,
      show Nat.card {x // B.image x ≤ C} = _ from B.right_count C]
    exact sum_congr rfl fun r _ => congrFun he (some ⟨i,.inr (r,C)⟩)

abbrev Copies (a : ι → ℕ) := Σ i, Fin (a i)

def copies (U : ι → Act Q) (a : ι → ℕ) (k : Copies a) := U k.1

omit [Fintype I] [Finite Q] in
lemma measure_copies (U : ι → Act Q) (a : ι → ℕ) (p : Probe Q D) :
    measure D (Act.pi (copies U a)) p = ∏ i, measure D (U i) p ^ a i := by
  rw [measure_pi,Fintype.prod_sigma]
  simp [copies]

def pad (C : Act Q) (U : ι → Act Q) : Option ι → Act Q
  | none => C
  | some i => U i

omit [Fintype I] [Finite Q] in
lemma measure_pad (C : Act Q) (U : ι → Act Q) (p : Probe Q D) :
    measure D (Act.pi (pad C U)) p = measure D C p * measure D (Act.pi U) p := by
  rw [measure_pi,measure_pi,Fintype.prod_option]
  rfl

omit [Fintype I] [Finite Q] in
lemma measure_pair {κ : Type} [Fintype κ] (U : ι → Act Q) (V : κ → Act Q)
    (p : Probe Q D) :
    measure D (Act.pi (Sum.elim U V)) p =
      measure D (Act.pi U) p * measure D (Act.pi V) p := by
  rw [measure_pi,measure_pi,measure_pi,Fintype.prod_sum_type]
  rfl

lemma collision_modules (hm : m ≠ 0) (U : ι → Act Q) (h : ∀ i, (U i).Killed m)
    (hw : Function.Injective fun i => Nat.card (U i))
    (hc : Fintype.card ι = @Fintype.card (Probe Q D × Pr m) (Fintype.ofFinite _) + 1) :
    ∃ (a b : ι → ℕ) (i : ι), 0 < a i ∧ (∀ j, 0 < b j → Nat.card (U j) < Nat.card (U i)) ∧
      measure D (Act.pi (copies U a)) = measure D (Act.pi (copies U b)) := by
  let _ := Fintype.ofFinite (Probe Q D × Pr m)
  let v (i : ι) (k : Probe Q D × Pr m) := (measure D (U i) k.1).factorization k.2.val
  obtain ⟨a,b,i,hi,hb,e⟩ := separate v hc _ hw
  refine ⟨a,b,i,hi,hb,?_⟩
  funext p
  rw [measure_copies,measure_copies]
  exact smooth_product hm _ (fun j => smooth_measure D (h j) p) a b fun q => e (p,q)

end TwoProfiles.Tests
