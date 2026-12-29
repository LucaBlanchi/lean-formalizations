module

public import Proofs.Fibres

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {X Y B W : Type} [Fintype W] [Fintype X]

/-- At most Δ monomials through any x-coordinate. -/
def incidence (S : System X Y B W) (Δ : ℕ) :=
  ∃ E : X → Finset (Y × B), (∀ i, (E i).card ≤ Δ) ∧
    ∀ b y x, S.T b y x = ∑ i, ∑ e ∈ E i, x i * y e.1 * b e.2

omit [Fintype W] in
lemma sparsity {S : System X Y B W} {Δ : ℕ} (h : incidence S Δ) : Sparse S Δ := by
  obtain ⟨E,hE,hT⟩ := h
  intro x
  let R := (nonzero x).biUnion E
  have hr : R.card ≤ Δ * (nonzero x).card := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun i _ => hE i)).trans ?_)
    rw [smul_eq_mul,mul_comm]
  refine ⟨R.image Prod.fst,R.image Prod.snd,card_image_le.trans hr,card_image_le.trans hr,?_,?_⟩
  · intro b y y' he
    simp only [hT]
    apply sum_congr rfl
    intro i hi
    by_cases hz : x i = 0
    · simp [hz]
    apply sum_congr rfl
    intro e he'
    rw [he _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,he'⟩))]
  · intro y b b' he
    simp only [hT]
    apply sum_congr rfl
    intro i hi
    by_cases hz : x i = 0
    · simp [hz]
    apply sum_congr rfl
    intro e he'
    rw [he _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,he'⟩))]

def distance {A : Type} [Fintype A] (U Z : Submodule F (Bits A)) (d : ℕ) :=
  ∀ v, (∀ a ∈ U, pairing v a = 0) → (∃ a ∈ Z, pairing v a ≠ 0) → d ≤ (nonzero v).card

lemma distance_imp {A : Type} [Fintype A] {U Z : Submodule F (Bits A)} {d : ℕ}
    (h : distance U Z d) : dualDistance U Z d := by
  intro I hI u hu hv a ha
  obtain ⟨v,rfl⟩ := represent u
  by_contra e
  exact hI.not_ge ((h v hv ⟨a,ha,e⟩).trans (weights I v hu))

variable [Fintype Y] [Fintype B]

/-- §2 from the code parameters. For fixed C and Δ the test size grows
linearly in the dual distance. The number of completions is simultaneously
prescribed for the two cosets by the rank of the trilinear slice. -/
theorem core (S : System X Y B W) (C Δ d : ℕ)
    (hU : S.U ≤ S.Z) (hV : S.V ≤ S.L) (hs : S.star ∈ S.L)
    (fill : ∀ a ∈ LinearMap.range S.H, ∃ x, S.H x = a ∧
      (nonzero x).card ≤ C * (nonzero a).card)
    (d₂ : distance S.U S.Z d) (d₃ : distance S.V S.L d)
    (h₂ : ∀ b ∈ S.L, ∀ y ∈ S.U, ∀ x, S.H x = 0 → S.T b y x = 0)
    (h₃ : ∀ b ∈ S.V, ∀ y ∈ S.Z, ∀ x, S.H x = 0 → S.T b y x = 0)
    (ht : incidence S Δ) :
    (∀ (I : Finset Y) (J : Finset W) (K : Finset B),
      max I.card K.card + Δ * (C * J.card) < d → ∀ a : Words I J K,
      S.law 0 (fun b y z => if observe I J K b y z = a then 1 else 0) =
      S.law S.star (fun b y z => if observe I J K b y z = a then 1 else 0)) ∧
    ∃ (I : Finset Y) (J : Finset W), ∀ b : S.V, ∀ a : Bits I × Bits J,
      S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1 := by
  have h : Bounds S C Δ d := ⟨hU,hV,hs,fill,distance_imp d₂,distance_imp d₃,h₂,h₃,sparsity ht⟩
  exact ⟨fun I J K hsize => marginal_bound h I J K (by omega) (by omega),System.counts h⟩

end SoficEntropy
