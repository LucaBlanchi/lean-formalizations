module

public import Matrices.SylvesterWeight
public import Matrices.RationalBlocks

@[expose] public section


namespace Matrices
open Matrix MeasureTheory Filter
open scoped ENNReal
variable {k l : ℕ}

def sylvesterCop (p : ShiftPair k l) : Prop :=
  IsCoprime (p.1.map (Int.castRingHom ℚ)).charpoly (p.2.map (Int.castRingHom ℚ)).charpoly

def sylvesterPair (u : ShiftTriple k l) : ShiftPair k l := (u.1,u.2.1)

theorem sylvester_coprime_sum {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    {L : ℝ} (hL : 0 < L) (p : ShiftPair k l) (hp : sylvesterCop p) :
    (∑' Z : Matrix (Fin k) (Fin l) ℤ, ∫⁻ X in matrixCube (Fin k) (Fin l),
      sylvesterWeight R S L (p.1,p.2,Z) X ∂matrixVolume (Fin k) (Fin l)) =
      ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1}) := by
  let _ : Countable (Matrix (Fin k) (Fin l) ℤ) := inferInstanceAs (Countable (Fin k → Fin l → ℤ))
  have he {α : Type} (A : Matrix α α ℤ) :
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = A.map Int.cast := by
    ext; simp
  have hh := rational_blocks_coprime hp
  rw [he,he] at hh
  have h := block_ball (fun i j => ⟨p.1 i j,rfl⟩) (fun i j => ⟨p.2 i j,rfl⟩)
    hh hR hS 0 hL
  rw [← lintegral_tsum (f := fun Z => sylvesterWeight R S L (p.1,p.2,Z))
    (fun Z => (measurable_sylvesterWeight _ _ _ _).aemeasurable)]
  simp only [add_zero,Fintype.card_fin] at h
  exact h

theorem sylvester_small_det_average {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    {L : ℝ} (hL : 0 < L) {c : ℝ} (P : ShiftPair k l → Prop)
    (hp : ∀ p, P p → sylvesterCop p)
    (hc : ∀ s : Finset (ShiftPair k l), (∀ p ∈ s, P p) → (s.card:ℝ) ≤ c) :
    (∫⁻ X in matrixCube (Fin k) (Fin l), ∑' u : {u : ShiftTriple k l // P (sylvesterPair u)},
      sylvesterWeight R S L u.val X ∂matrixVolume (Fin k) (Fin l)) ≤
      ENNReal.ofReal c * (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1})) := by
  let _ : Countable (ShiftTriple k l) := inferInstanceAs
    (Countable ((Fin k → Fin k → ℤ) × (Fin l → Fin l → ℤ) × (Fin k → Fin l → ℤ)))
  let I := {u : ShiftTriple k l // P (sylvesterPair u)}
  let b := fun u : I => sylvesterPair u.val
  rw [lintegral_tsum (f := fun u : I => sylvesterWeight R S L u.val)
    (fun u => (measurable_sylvesterWeight _ _ _ _).aemeasurable)]
  apply finite_density_tsum P b (fun u => u.property) hc
  intro z hz
  let g := fun t => ∫⁻ X in matrixCube (Fin k) (Fin l),
      sylvesterWeight R S L (z.1,z.2,t) X ∂matrixVolume (Fin k) (Fin l)
  have he (u : {u : I // b u = z}) : (z.1,z.2,u.val.val.2.2) = u.val.val := by
    exact congrArg (fun p => (p.1,p.2,u.val.val.2.2)) u.property.symm
  have hi : Function.Injective (fun u : {u : I // b u = z} => u.val.val.2.2) := by
    intro u v huv
    exact Subtype.ext (Subtype.ext ((he u).symm.trans
      ((congrArg (fun t => (z.1,z.2,t)) huv).trans (he v))))
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hi g).trans_eq
    (sylvester_coprime_sum hR hS hL z (hp z hz)))
  apply ENNReal.tsum_le_tsum
  intro u
  unfold g
  rw [he]

end Matrices
namespace Matrices
open Matrix MeasureTheory Filter
open scoped ENNReal
variable {k l : ℕ}

def sylvesterOrder (D : ℝ) (u : ShiftTriple k l) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D ∧
    ∃ X : Matrix (Fin k) (Fin l) ℤ, X * u.2.1 - u.1 * X = d • u.2.2

def sylvesterBounded (N : ℕ) (D : ℝ) (u : ShiftTriple k l) : Prop :=
  pairBox N (sylvesterPair u) ∧ sylvesterCop (sylvesterPair u) ∧ sylvesterOrder D u

private theorem tsum_cover {I : Type*} (P Q R : I → Prop) (h : ∀ i, P i → Q i ∨ R i)
    (f : I → ℝ≥0∞) :
    (∑' u : {u // P u}, f u.val) ≤
      (∑' u : {u // Q u}, f u.val) + (∑' u : {u // R u}, f u.val) := by
  classical
  erw [tsum_subtype {u | P u} f,tsum_subtype {u | Q u} f,tsum_subtype {u | R u} f,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases hu : P u
  · rw [Set.indicator_of_mem (show u ∈ {u | P u} from hu)]
    rcases h u hu with hq|hr
    · rw [Set.indicator_of_mem (show u ∈ {u | Q u} from hq)]
      exact le_self_add
    · rw [Set.indicator_of_mem (show u ∈ {u | R u} from hr)]
      exact le_add_self
  · rw [Set.indicator_of_notMem (show u ∉ {u | P u} from hu)]
    exact zero_le

theorem sylvester_box_decay (k l : ℕ) (hm : 0 < k*l)
    {A ε δ : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} {L : ℝ}, R.det ≠ 0 → S.det ≠ 0 → 0 < L →
    (∫⁻ X in matrixCube (Fin k) (Fin l),
      ∑' u : {u : ShiftTriple k l // sylvesterBounded ⌈A*T⌉₊ (T^(((k*l:ℕ):ℝ)-ε)) u},
        sylvesterWeight R S L u.val X ∂matrixVolume (Fin k) (Fin l)) ≤
      ENNReal.ofReal (δ*T^(k*k+l*l)) *
        (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1})) := by
  obtain ⟨η,hη,hsmall⟩ := sylvester_pair_small_det k l hm hA (half_pos hδ)
  filter_upwards [eventually_ge_atTop (0:ℝ),hsmall,
    sylvester_restricted_decay k l hm hA hη hε (half_pos hδ)] with T hT hh hg
  intro R S L hR hS hL
  let D := T^(((k*l:ℕ):ℝ)-ε)
  let H := η*T^(k*l)
  let N := ⌈A*T⌉₊
  let P := fun p : ShiftPair k l => pairBox N p ∧ sylvesterCop p ∧
    ((sylvesterMatrix p.1 p.2).det.natAbs:ℝ) < H
  let Q := fun u : ShiftTriple k l => P (sylvesterPair u)
  let U := fun u : ShiftTriple k l => sylvesterRestricted N H D u
  have hcov (u : ShiftTriple k l) (hu : sylvesterBounded N D u) : Q u ∨ U u := by
    rcases lt_or_ge ((sylvesterMatrix u.1 u.2.1).det.natAbs:ℝ) H with h|h
    · exact .inl ⟨hu.1,hu.2.1,h⟩
    · exact .inr ⟨hu.1,h,hu.2.2⟩
  have hs := sylvester_small_det_average hR hS hL P (fun _ hp => hp.2.1)
    (c := δ/2*T^(k*k+l*l)) (fun s h => hh s (fun u hu => ⟨(h _ hu).1,(h _ hu).2.2⟩))
  refine (lintegral_mono (fun X => tsum_cover _ Q U hcov
    (fun u => sylvesterWeight R S L u X))).trans ?_
  let _ : Countable (ShiftTriple k l) := inferInstanceAs
    (Countable ((Fin k → Fin k → ℤ) × (Fin l → Fin l → ℤ) × (Fin k → Fin l → ℤ)))
  have hf : Measurable (fun X => ∑' u : {u // Q u}, sylvesterWeight R S L u.val X) :=
    Measurable.tsum (fun _ => measurable_sylvesterWeight _ _ _ _)
  rw [lintegral_add_left hf]
  refine (add_le_add hs (hg hR hS hL)).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,add_halves]

end Matrices
