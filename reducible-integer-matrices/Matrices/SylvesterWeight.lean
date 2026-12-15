module

public import Matrices.SylvesterClass
public import Matrices.MatrixKernel
public import Matrices.TwoBlockAverageBound

@[expose] public section


namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section

theorem finite_density_tsum {α β : Type*} (P : β → Prop) (b : α → β)
    (hb : ∀ a, P (b a)) {c : ℝ} (hc : ∀ s : Finset β, (∀ a ∈ s, P a) → (s.card:ℝ) ≤ c)
    {f : α → ℝ≥0∞} {V : ℝ≥0∞} (h : ∀ z, P z → (∑' a : {x // b x = z}, f a.val) ≤ V) :
    (∑' a, f a) ≤ ENNReal.ofReal c * V := by
  classical
  let e : α ≃ (Σ z : {z // P z}, {a : α // b a = z.val}) :=
    { toFun := fun a => ⟨⟨b a,hb a⟩,⟨a,rfl⟩⟩
      invFun := fun a => a.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨z,hz⟩,⟨a,ha⟩⟩
        dsimp only at ha
        subst z
        rfl }
  rw [← e.symm.tsum_eq f, ENNReal.tsum_sigma', ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have hh := hc (s.map (Function.Embedding.subtype P))
    (fun z hz => by obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz; exact a.property)
  rw [Finset.card_map] at hh
  calc
    _ ≤ ∑ _ ∈ s, V := Finset.sum_le_sum (fun z _ => h z.val z.property)
    _ = (s.card:ℝ≥0∞) * V := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hh) _

variable {k l : ℕ}

def sylvesterWeight (R : Matrix (Fin k) (Fin k) ℝ) (S : Matrix (Fin l) (Fin l) ℝ)
    (L : ℝ) (u : ShiftTriple k l) (X : Matrix (Fin k) (Fin l) ℝ) :=
  frobIndicator L (R * (u.2.2.map Int.cast +
    sylvester (u.1.map Int.cast) (u.2.1.map Int.cast) X) * S)

theorem measurable_sylvesterWeight (R : Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin l) (Fin l) ℝ) (L : ℝ) (u : ShiftTriple k l) :
    Measurable (sylvesterWeight R S L u) := by
  have h := measurable_matrix_kernel R (u.1.map Int.cast) (u.2.1.map Int.cast) S
    (measurable_frob_ball _ _ L) measurable_id (measurable_const (a := u.2.2))
    (measurable_const (a := 0))
  simp only [add_zero,id_eq] at h
  exact h

def sylvesterTranslate (u : ShiftTriple k l) (a : Matrix (Fin k) (Fin l) ℤ) :
    ShiftTriple k l := (u.1,u.2.1,u.2.2 + (a*u.2.1-u.1*a))

theorem sylvesterWeight_translate (R : Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin l) (Fin l) ℝ) (L : ℝ) (u : ShiftTriple k l)
    (a : Matrix (Fin k) (Fin l) ℤ) (X : Matrix (Fin k) (Fin l) ℝ) :
    sylvesterWeight R S L (sylvesterTranslate u a) X =
      frobIndicator L (R * (u.2.2.map Int.cast +
        sylvester (u.1.map Int.cast) (u.2.1.map Int.cast) (a.map Int.cast + X)) * S) := by
  unfold sylvesterWeight sylvesterTranslate
  dsimp only
  rw [map_add,← add_assoc]
  congr 4
  ext i j
  simp [sylvester,Matrix.mul_apply]

end
end Matrices
namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
variable {k l : ℕ}

theorem sylvester_weight_class {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    {L : ℝ} (hL : 0 < L) (u : ShiftTriple k l)
    {H : ℝ} (hH : 0 < H) (hu : H ≤ ((sylvesterMatrix u.1 u.2.1).det.natAbs:ℝ)) :
    (∑' a : Matrix (Fin k) (Fin l) ℤ, ∫⁻ X in matrixCube (Fin k) (Fin l),
      sylvesterWeight R S L (sylvesterTranslate u a) X ∂matrixVolume (Fin k) (Fin l)) ≤
      ENNReal.ofReal (H⁻¹) *
        (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1})) := by
  let _ : Countable (Matrix (Fin k) (Fin l) ℤ) := inferInstanceAs (Countable (Fin k → Fin l → ℤ))
  have hd : (sylvesterMatrix (u.1.map (Int.castRingHom ℝ))
      (u.2.1.map (Int.castRingHom ℝ))).det = ((sylvesterMatrix u.1 u.2.1).det:ℝ) := by
    rw [sylvesterMatrix_map]
    exact (RingHom.map_det _ _).symm
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,← hd] at hu
  have hn := abs_pos.mp (hH.trans_le hu)
  rw [← lintegral_tsum (f := fun a => sylvesterWeight R S L (sylvesterTranslate u a))
    (fun a => (measurable_sylvesterWeight _ _ _ _).aemeasurable)]
  simp only [sylvesterWeight_translate,frobIndicator]
  refine (sylvester_class_average hn hR hS (u.2.2.map Int.cast) hL).le.trans ?_
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using one_div_le_one_div_of_le hH hu

end Matrices

namespace Matrices
open Matrix MeasureTheory
open scoped ENNReal
variable {k l : ℕ}

def sylvesterRestricted (N : ℕ) (H D : ℝ) (u : ShiftTriple k l) : Prop :=
  pairBox N (u.1,u.2.1) ∧ H ≤ ((sylvesterMatrix u.1 u.2.1).det.natAbs:ℝ) ∧
  ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ D ∧
    ∃ X : Matrix (Fin k) (Fin l) ℤ, X * u.2.1 - u.1 * X = d • u.2.2

theorem sylvester_restricted_integral {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    {L : ℝ} (hL : 0 < L) {H D c : ℝ} (hH : 0 < H) {N N' : ℕ}
    (hN : (k+l)*N ≤ N') (hc : ∀ s : Finset (ShiftTriple k l),
    (∀ u ∈ s, sylvesterRestricted N H D u ∧ (∀ i j, (u.2.2 i j).natAbs ≤ N')) →
      (s.card:ℝ) ≤ c) :
    (∫⁻ X in matrixCube (Fin k) (Fin l), ∑' u : {u : ShiftTriple k l // sylvesterRestricted N H D u},
      sylvesterWeight R S L u.val X ∂matrixVolume (Fin k) (Fin l)) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (H⁻¹) *
        (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1}))) := by
  classical
  let _ : Countable (ShiftTriple k l) := inferInstanceAs
    (Countable ((Fin k → Fin k → ℤ) × (Fin l → Fin l → ℤ) × (Fin k → Fin l → ℤ)))
  let I := {u : ShiftTriple k l // sylvesterRestricted N H D u}
  let P := fun u : ShiftTriple k l => sylvesterRestricted N H D u ∧
    (∀ i j, (u.2.2 i j).natAbs ≤ N')
  have hex (u : I) : ∃ v a, P v ∧ sylvesterTranslate v a = u.val := by
    obtain ⟨hb,hd,d,h0,hD,X,hX⟩ := u.property
    obtain ⟨z,a,he,hz,hY⟩ := sylvester_representative hb h0 (X := X) (Z := u.val.2.2) hX
    exact ⟨(u.val.1,u.val.2.1,z),a,⟨⟨hb,hd,d,h0,hD,hY⟩,fun i j => (hz i j).trans hN⟩,
      Prod.ext rfl (Prod.ext rfl he.symm)⟩
  choose v a h using hex
  rw [lintegral_tsum (f := fun u : I => sylvesterWeight R S L u.val)
    (fun u => (measurable_sylvesterWeight _ _ _ _).aemeasurable)]
  apply finite_density_tsum P v (fun u => (h u).1) hc
  intro z hz
  let g := fun t => ∫⁻ X in matrixCube (Fin k) (Fin l),
      sylvesterWeight R S L (sylvesterTranslate z t) X ∂matrixVolume (Fin k) (Fin l)
  have he (u : {u : I // v u = z}) : sylvesterTranslate z (a u.val) = u.val.val := by
    exact (congrArg (fun y => sylvesterTranslate y (a u.val)) u.property.symm).trans (h u.val).2
  have hi : Function.Injective (fun u : {u : I // v u = z} => a u.val) := by
    intro u w huw
    apply Subtype.ext
    apply Subtype.ext
    exact (he u).symm.trans ((congrArg (sylvesterTranslate z) huw).trans (he w))
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hi g).trans
    (sylvester_weight_class hR hS hL z hH hz.1.2.1))
  apply ENNReal.tsum_le_tsum
  intro u
  unfold g
  rw [he]

end Matrices
namespace Matrices
open Matrix MeasureTheory Filter
open scoped ENNReal

theorem sylvester_restricted_decay (k l : ℕ) (hm : 0 < k*l)
    {A η ε δ : ℝ} (hA : 1 ≤ A) (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ {R : Matrix (Fin k) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin l) ℝ} {L : ℝ}, R.det ≠ 0 → S.det ≠ 0 → 0 < L →
    (∫⁻ X in matrixCube (Fin k) (Fin l),
      ∑' u : {u : ShiftTriple k l // sylvesterRestricted ⌈A*T⌉₊ (η*T^(k*l))
        (T^(((k*l:ℕ):ℝ)-ε)) u}, sylvesterWeight R S L u.val X ∂matrixVolume (Fin k) (Fin l)) ≤
      ENNReal.ofReal (δ*T^(k*k+l*l)) *
        (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1})) := by
  let B := ((k+l:ℕ):ℝ)*(A+1)
  have hk := Nat.pos_of_mul_pos_right hm
  have hl := Nat.pos_of_mul_pos_left hm
  have hk' : (1:ℝ) ≤ ((k+l:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+l by omega)
  have hB : 1 ≤ B := by unfold B; nlinarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    sylvester_triple_large_det k l hm hB hη hε (mul_pos hδ hη)] with T hT hh
  intro R S L hR hS hL
  have hT0 : 0 < T := by linarith
  have hN : (k+l)*⌈A*T⌉₊ ≤ ⌈B*T⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    refine le_trans ?_ (Nat.le_ceil _)
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one (show 0 ≤ A*T by positivity)]) (by positivity)
  have hN' : ⌈A*T⌉₊ ≤ ⌈B*T⌉₊ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hN
  refine (sylvester_restricted_integral hR hS hL (show 0 < η*T^(k*l) by positivity)
    hN (c := δ*η*T^(k*k+l*l+k*l)) ?_).trans_eq ?_
  · intro s hs
    apply hh s
    intro u hu
    obtain ⟨⟨⟨h₁,h₂⟩,hd,hX⟩,hz⟩ := hs _ hu
    exact ⟨⟨fun i j => (h₁ i j).trans hN',fun i j => (h₂ i j).trans hN',hz⟩,hd,hX⟩
  · rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [pow_add]
    field_simp

end Matrices
