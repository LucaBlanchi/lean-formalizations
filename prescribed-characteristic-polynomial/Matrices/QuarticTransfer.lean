module

public import Matrices.QuarticBox

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

def intInterval (R : ℝ) : Finset ℤ := Finset.Icc (-⌊R⌋) ⌊R⌋

@[simp] theorem mem_intInterval {R : ℝ} {a : ℤ} :
    a ∈ intInterval R ↔ |(a : ℝ)| ≤ R := by
  rw [intInterval, Finset.mem_Icc, abs_le, neg_le, Int.le_floor, Int.cast_neg,
    Int.le_floor, neg_le]

theorem intEntryBound_finite (n : ℕ) (R : ℝ) :
    {A : IntSquare n | IntEntryBound R A}.Finite := by
  have hr : (Set.univ.pi (fun _ : Fin n => (intInterval R : Set ℤ))).Finite :=
    Set.Finite.pi fun _ => Finset.finite_toSet _
  have hm := Set.Finite.pi (fun _ : Fin n => hr)
  refine (hm.image Matrix.of).subset ?_
  exact fun A h => ⟨fun i j => A i j,fun i _ j _ => mem_intInterval.mpr (h i j), rfl⟩

def singularAlternating (T : ℝ) : Finset (IntSquare 6) :=
  ((intEntryBound_finite 6 T).subset
    (show {A : IntSquare 6 | IntEntryBound T A ∧ AlternatingMatrix A ∧ A.det = 0} ⊆ _
      from fun _ h => h.1)).toFinset

@[simp] theorem mem_singularAlternating {T : ℝ} {A : IntSquare 6} :
    A ∈ singularAlternating T ↔ IntEntryBound T A ∧ AlternatingMatrix A ∧ A.det = 0 :=
  Set.Finite.mem_toFinset _

def centeredEvenFamily (b : Body) (T : ℝ) : Finset (IntSquare 4) :=
  ((intEntryBound_finite 4 T).subset
    (show {A : IntSquare 4 | IntEntryBound T A ∧ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      CenteredEven A} ⊆ _ from fun _ h => h.1)).toFinset

@[simp] theorem mem_centeredEvenFamily {b : Body} {T : ℝ} {A : IntSquare 4} :
    A ∈ centeredEvenFamily b T ↔ IntEntryBound T A ∧ InRegion b T (A.map (Int.castRingHom ℚ)) ∧
      CenteredEven A := Set.Finite.mem_toFinset _

theorem centeredEvenFamily_upper (b : Body) (T : ℝ) :
    (centeredEvenFamily b T).card ≤ (singularAlternating (16*T)).card * (intInterval (4*T)).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun A => (quarticWedge (quarticCenter A), A.trace))
  · intro A h
    obtain ⟨ha,_,he⟩ := mem_centeredEvenFamily.mp h
    refine Finset.mem_product.mpr ⟨mem_singularAlternating.mpr ⟨?_,quarticWedge_alt _,
      (centeredEven_iff A).mp he⟩,mem_intInterval.mpr (quartic_trace_le ha)⟩
    rw [show (16:ℝ)*T = 2*(8*T) by ring]
    exact quarticWedge_bound (quarticCenter_bound ha)
  · intro A _ B _ he
    exact centeredEven_encode_inj (congrArg Prod.snd he) (congrArg Prod.fst he)

theorem centeredEvenFamily_lower (b : Body) (T : ℝ) :
    (singularAlternating (T/16)).card * (intInterval (T/16)).card ≤
      (centeredEvenFamily b T).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p => quarticTranslate (quarticLift p.1) p.2)
  · rintro ⟨A,t⟩ h
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp h
    obtain ⟨hb,hal,hd⟩ := mem_singularAlternating.mp ha
    have hh := quarticTranslate_bound hb (mem_intInterval.mp ht)
    let B := quarticTranslate (quarticLift A) t
    have hB (i j) : |(B i j : ℝ)| ≤ T := by linarith [hh i j, abs_nonneg (B i j : ℝ)]
    refine mem_centeredEvenFamily.mpr ⟨hB,⟨fun i j => ⟨B i j,rfl,hB i j⟩,?_⟩,
      centeredEven_lift hal hd t⟩
    intro _
    have hs (i j) : (B i j : ℝ)^2 ≤ (4*(T/16))^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hh i j) 2
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs i j))
    simp only [Matrix.map_apply, Int.coe_castRingHom, Rat.cast_intCast]
    refine le_trans hsum ?_
    simp
    linarith
  · rintro ⟨A,s⟩ ha ⟨B,t⟩ hb he
    obtain ⟨hab,hst⟩ := centeredEven_decode_inj
      (mem_singularAlternating.mp (Finset.mem_product.mp ha).1).2.1
      (mem_singularAlternating.mp (Finset.mem_product.mp hb).1).2.1 he
    exact Prod.ext hab hst

end
end Matrices
