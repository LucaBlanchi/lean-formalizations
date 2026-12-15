module

public import Matrices.QuadraticTail
public import Matrices.GaloisProportion
public import Matrices.IntrinsicSection
public import Matrices.PlaneInvariantProbability
public import Matrices.BinaryFour
public import Matrices.IncidenceSqueeze

@[expose] public section


namespace Matrices
open Matrix Module Finset Real Filter
noncomputable section

def BinaryResidues {n : ℕ} (u : Fin n → Fin 2) (m : Fin 2 → ℕ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ (Q : ℕ) (B : Finset (Matrix (FlagEntry u) Unit (ZMod Q))),
    0 < Q ∧ (1-ε) * Q^Fintype.card (FlagEntry u) ≤ (B.card : ℝ) ∧
    ∀ (γ : GL (Fin n) ℤ) (v : FlagEntry u → ℤ),
      (entryColumn v).map (Int.castRingHom (ZMod Q)) ∈ B →
      HasPattern m ((flagIntMatrix u γ v).map (Int.castRingHom ℚ)).charpoly true

set_option maxHeartbeats 800000 in
theorem binary_residues (m : Fin 2 → ℕ) (hm : ∀ i, 0 < m i) :
    BinaryResidues (flagLevel m) m := by
  classical
  intro ε hε
  obtain ⟨c,hc,h⟩ := prime_sqrt_decay (tuplePrimeThreshold m) (Nat.succ_pos _)
    (tupleDelta_pos m) (tupleDelta_lt_one m)
  have he : Tendsto (fun S : ℝ => exp (-c*sqrt (log S))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp ((tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop_of_neg
      (neg_neg_of_pos hc))
  obtain ⟨S,hS,hl,hε'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_log_atTop.eventually (eventually_ge_atTop (16*log (2*(tuplePrimeThreshold m:ℝ))))).and
    (he.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨P,hP,_,hd⟩ := h hS hl
  let q : ↥P → ℕ := Subtype.val
  have hp (j : ↥P) : (q j).Prime := (hP j j.property).1
  have hq (j : ↥P) : 2 * (∑ i, m i) ^ 2 ≤ q j :=
    le_trans (Nat.le_succ _) (hP j j.property).2.le
  have hc : Pairwise fun i j => (q i).Coprime (q j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (Subtype.val_injective.ne hij)
  have hp' (j : ↥P) : Fact (q j).Prime := ⟨hp j⟩
  have hn (j : ↥P) : q j ≠ 0 := (hp j).ne_zero
  let Q := ∏ j,q j
  have hQ : 0 < Q := prod_pos fun j _ => (hp j).pos
  let : NeZero Q := ⟨hQ.ne'⟩
  let σ := fun i => finRotate (m i)
  let t : Finset (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q)) :=
    univ.filter (fun A => ∀ j,matrixCRTEquiv q hn hc A j ∈ entryBad m σ (q j))
  refine ⟨Q,tᶜ,hQ,?_,?_⟩
  · have hb : (t.card : ℝ) / (Q : ℝ) ^ Fintype.card (FlagEntry (flagLevel m)) ≤ ε := by
      have hh := allowedMatrixCRT_density q hn hc (fun j => entryBad m σ (q j))
        (fun j => entryBad_density m σ (hq j))
      rw [Fintype.card_unit,Nat.mul_one,Nat.card_eq_fintype_card] at hh
      rw [Fintype.card_subtype,Fintype.card_coe] at hh
      exact hh.trans (hd.trans hε'.le)
    have hcard : Fintype.card (Matrix (FlagEntry (flagLevel m)) Unit (ZMod Q)) =
        Q ^ Fintype.card (FlagEntry (flagLevel m)) := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (FlagEntry (flagLevel m) → Unit → ZMod Q) = _
      rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_unique,pow_one,Nat.card_eq_fintype_card]
    rw [card_compl,Nat.cast_sub (card_le_univ t),hcard,Nat.cast_pow]
    have hh := (div_le_iff₀ (by positivity)).mp hb
    linarith
  · intro γ v hv
    have hbad := mem_compl.mp hv
    simp only [t,mem_filter,mem_univ,true_and,not_forall] at hbad
    obtain ⟨j,hj⟩ := hbad
    rw [matrixCRTEquiv_intCast] at hj
    refine flagEntry_pattern m hm γ (fun i => (entryDiagonal m v i).map
      (Int.castRingHom (ZMod (q j)))) ?_ v (fun _ => rfl)
    by_contra hu
    apply hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [entryDiagonalMap_cast,mem_tupleBad_iff,Equiv.symm_apply_apply]
    exact hu

theorem binary_parameters {n : ℕ} (m : Fin 2 → ℕ) (hm : ∀ i, 0 < m i)
    (hn : (∑ i,m i) = n) (b : Body) :
    ∃ u : Fin n → Fin 2, Monotone u ∧ (∀ i, (univ.filter (fun j => u j = i)).card = m i) ∧
      BinaryTail u m b ∧ BinaryResidues u m := by
  let d := fun i => m i - 1
  have he : m = flagSizes d := funext fun i => (Nat.sub_add_cancel (hm i)).symm
  subst n
  rw [he]
  exact ⟨_,flagLevel_mono _,flagLevel_fiber _,fun hδ => binary_unbalanced d b hδ,
    binary_residues _ (fun _ => Nat.succ_pos _)⟩

end
end Matrices

namespace Matrices
open Matrix Module Finset Real Filter
noncomputable section

variable {l : ℕ} {u : Fin (2+l) → Fin 2}

theorem quadratic_entry_lower (hu : Monotone u) (hs : BinaryResidues u ![2,l])
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ {C : ℝ} (b : Body) {T : ℝ}, 0 < T →
      ∀ W : RationalPlane (2+l), binaryBalanced u l C W.val →
      Q * (C * rationalHeight W.val ^ ((l:ℝ)⁻¹)) ≤ ε * T →
      (1-ε) * (T-ε*T)^Fintype.card (FlagEntry u) *
        (sectionVolume u b (euclideanSpan W.val) / rationalHeight W.val^(2+l)) ≤
      (quadraticPlaneCount l b T W : ℝ) := by
  classical
  obtain ⟨Q,B,hQ,hB,hv⟩ := hs hε
  let : NeZero Q := ⟨hQ.ne'⟩
  refine ⟨Q,hQ,?_⟩
  intro C b T ht W hbal hr
  obtain ⟨g,e,hw,heq,hd,hc⟩ := hbal
  let d := Fintype.card (FlagEntry u)
  let V := sectionVolume u b (euclideanSpan W.val)
  let H := rationalHeight W.val ^ (2+l)
  let r := (Q:ℝ) * latticeCellRadius (entryLattice e)
  have hr' : r ≤ ε*T := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg Q)).trans hr
  have he' : ε*T ≤ T := mul_le_of_le_one_left ht.le he
  let v (a : ↥B) : FlagEntry u → ℤ := fun i => (a.val i ()).val
  let z (a : ↥B) (y : FlagEntry u → ℤ) := v a + Q • y
  let f (a : ↥B) (y : FlagEntry u → ℤ) :=
    (flagIntMatrix u g (z a y)).map (Int.castRingHom ℚ)
  have hz (a : ↥B) y : (entryColumn (z a y)).map (Int.castRingHom (ZMod Q)) = a.val := by
    ext i j
    cases j
    simp [entryColumn,z,v,nsmul_eq_mul]
  have hi {a a' : ↥B} {y y'} (h : f a y = f a' y') : a = a' ∧ y = y' := by
    have hh := flagIntMatrix_injective u g (a₁ := z a y) (a₂ := z a' y')
      (by
        ext i j
        exact Int.cast_injective (α := ℚ) (Matrix.ext_iff.mpr h i j))
    have ha : a = a' := Subtype.ext (by rw [← hz a y,← hz a' y',hh])
    subst a'
    refine ⟨rfl,?_⟩
    funext i
    have hy := congrFun (add_left_cancel hh) i
    simp only [Pi.smul_apply, nsmul_eq_mul] at hy
    exact mul_left_cancel₀ (by exact_mod_cast hQ.ne' : (Q:ℤ) ≠ 0) hy
  have hk (a : ↥B) := section_coset_sandwich u hu g W.val hw e heq b (v a) hQ ht
    (hr'.trans he')
  let F (a : ↥B) := (hk a).1.toFinset.image (f a)
  have hl (a : ↥B) : (T-ε*T)^d * V ≤ ((F a).card : ℝ) * ((Q:ℝ)^d * H) := by
    have ha := (hk a).2.1
    rw [hd,Set.ncard_eq_toFinset_card _ (hk a).1] at ha
    unfold F
    rw [card_image_of_injective _ (fun _ _ h => (hi h).2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr he')
      (sub_le_sub_left hr' T) _) (sectionVolume_nonneg ..)).trans ha
  have hsub : univ.biUnion F ⊆ family b T (fun A : Mat (2+l) =>
      HasPattern ![2,l] A.charpoly true ∧ ∀ x ∈ W.val, A *ᵥ x ∈ W.val) := by
    intro A hA
    obtain ⟨a,_,hA⟩ := mem_biUnion.mp hA
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hA
    refine mem_family.mpr ⟨(hk a).1.mem_toFinset.mp hy,hv g _ ?_,
      binary_entry_preserves u g W.val hw (z a y)⟩
    rw [hz]
    exact a.property
  have hf : (∑ a, (F a).card) ≤ quadraticPlaneCount l b T W := by
    refine le_trans (b := (univ.biUnion F).card) ?_ (card_le_card hsub)
    rw [card_biUnion]
    intro a _ a' _ h
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y',_,hy⟩ := mem_image.mp hx'
    exact h (hi hy.symm).1
  have hh := sum_le_sum (s := univ) (fun a _ => hl a)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,← sum_mul,← Nat.cast_sum] at hh
  have hH : 0 < H := pow_pos (rationalHeight_pos _) _
  have hQ' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hH).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hQ' d)
  calc
    _ = (1-ε) * Q^d * ((T-ε*T)^d * V) := by unfold d V; ring
    _ ≤ (B.card : ℝ) * ((T-ε*T)^d * V) := mul_le_mul_of_nonneg_right hB
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr he') d) (sectionVolume_nonneg ..))
    _ ≤ (quadraticPlaneCount l b T W : ℝ) * ((Q:ℝ)^d * H) :=
      hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (by positivity))
    _ = _ := by ring

end
end Matrices

namespace Matrices
open Finset Real Filter
noncomputable section

theorem finite_incidence_squeeze {α : Type} (s t : Finset α) (h : s ⊆ t) (f g : α → ℝ)
    (P : α → Prop) {a b D L U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hl : ∀ i ∈ s, P i → a*g i ≤ f i) (hu : ∀ i ∈ s, P i → f i ≤ b*g i)
    (hc : ∀ i ∈ t, P i → f i ≤ D*g i)
    (hm : ∀ r ⊆ s, (∀ i ∈ r, ¬P i) → ∑ i ∈ r, g i ≤ L)
    (hn : ∀ r ⊆ t, (∀ i ∈ r, ¬P i) → ∑ i ∈ r, f i ≤ U) :
    a*((∑ i ∈ s,g i)-L) ≤ ∑ i ∈ s,f i ∧
    ∑ i ∈ s,f i ≤ U + b*∑ i ∈ s,g i ∧
    ∑ i ∈ t,f i ≤ U + b*(∑ i ∈ s,g i) + D*((∑ i ∈ t,g i)-(∑ i ∈ s,g i)) := by
  classical
  have h0 := hm _ (filter_subset (fun i => ¬P i) s) (fun _ hi => (mem_filter.mp hi).2)
  have h1 (r : Finset α) (hr : r ⊆ t) := hn _ ((filter_subset (fun i => ¬P i) r).trans hr)
    (fun _ hi => (mem_filter.mp hi).2)
  have h2 (r : Finset α) {c : ℝ} (hpos : 0 ≤ c) (hhi : ∀ i ∈ r, P i → f i ≤ c*g i) :
      ∑ i ∈ r.filter P, f i ≤ c * ∑ i ∈ r,g i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset P r) (fun i _ _ => hg i)) hpos)
    rw [mul_sum]
    exact sum_le_sum (fun i hi => hhi i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  have h3 (r : Finset α) (hr : r ⊆ t) :
      ∑ i ∈ r,f i ≤ U + ∑ i ∈ r.filter P, f i := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not r P f).symm.trans_le
      (add_le_add_right (h1 r hr) _)
  refine ⟨?_,(h3 s h).trans (add_le_add_right (h2 s hb hu) U),?_⟩
  · have hh : (∑ i ∈ s,g i)-L ≤ ∑ i ∈ s.filter P,g i :=
      sub_le_iff_le_add.mpr ((sum_filter_add_sum_filter_not s P g).symm.trans_le
        (add_le_add_right h0 _))
    refine (mul_le_mul_of_nonneg_left hh ha).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun i hi => hl i (mem_filter.mp hi).1 (mem_filter.mp hi).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset P s) (fun i _ _ => hf i))
  · have hh := h2 (t \ s) hd (fun i hi => hc i (mem_sdiff.mp hi).1)
    rw [sum_sdiff_eq_sub h] at hh
    refine (h3 t (Subset.refl _)).trans ?_
    rw [add_assoc]
    apply add_le_add_right
    have hh' := add_le_add (h2 s hb hu) hh
    have he : (t \ s).filter P = t.filter P \ s.filter P := by
      ext i
      constructor
      · intro hi
        obtain ⟨hit,hp⟩ := mem_filter.mp hi
        obtain ⟨hit,his⟩ := Finset.mem_sdiff.mp hit
        exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨hit,hp⟩,fun h => his (mem_filter.mp h).1⟩
      · intro hi
        obtain ⟨hit,his⟩ := Finset.mem_sdiff.mp hi
        obtain ⟨hit,hp⟩ := mem_filter.mp hit
        exact mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hit,fun h => his (mem_filter.mpr ⟨h,hp⟩)⟩,hp⟩
    rw [add_comm,he,sum_sdiff (filter_subset_filter P h)] at hh'
    exact hh'

theorem radius_small {x C l B ε : ℝ} (hc : 0 < C) (hl : 0 < l)
    (hx : x < l) (hb : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {H : ℝ}, 0 < H → H ≤ C*T^x → B*H^l⁻¹ ≤ ε*T := by
  have h : 0 < 1-x*l⁻¹ := sub_pos.mpr (by rw [← div_eq_mul_inv]; exact (div_lt_one hl).mpr hx)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop h).eventually (eventually_ge_atTop (B*C^l⁻¹/ε))] with T ht hT
  intro H hp hh
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le hh (by positivity : 0 ≤ l⁻¹)) hb).trans ?_
  rw [mul_rpow hc.le (by positivity),← rpow_mul ht.le,← mul_assoc]
  have hh' := (div_le_iff₀ hε).mp hT
  exact (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ T^(x*l⁻¹))).trans_eq
    (by rw [mul_comm _ ε,mul_assoc,← rpow_add ht,sub_add_cancel,rpow_one])

theorem radius_large {T C l B H : ℝ} (ht : 0 < T) (hc : 0 < C) (hl : 0 < l)
    (hb : 0 ≤ B) (hh : 0 < H) (h : H ≤ C*T^l) :
    B*H^l⁻¹ ≤ B*C^l⁻¹*T := by
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hh.le h (by positivity : 0 ≤ l⁻¹)) hb).trans_eq ?_
  rw [mul_rpow hc.le (by positivity),← rpow_mul ht.le,mul_inv_cancel₀ hl.ne',rpow_one,mul_assoc]

theorem quadraticPlane_upper_scaled {l : ℕ} {u : Fin (2+l) → Fin 2} (hu : Monotone u)
    {C R S T : ℝ} (b : Body) (ht : 0 < T) (hs : 1 ≤ S) (_hr : 0 ≤ R) (hrs : R ≤ S)
    (W : RationalPlane (2+l)) (h : binaryBalanced u l C W.val)
    (hc : C * rationalHeight W.val ^ ((l:ℝ)⁻¹) ≤ R*T) :
    (quadraticPlaneCount l b T W : ℝ)/T^Fintype.card (FlagEntry u) ≤
      (S+R)^Fintype.card (FlagEntry u) *
        (sectionVolume u b (euclideanSpan W.val) / rationalHeight W.val^(2+l)) := by
  have hs' : T ≤ S*T := le_mul_of_one_le_left ht.le hs
  have hr' := hc.trans (mul_le_mul_of_nonneg_right hrs ht.le)
  have he := quadratic_entry_upper hu b ht hs' W h hr'
  apply (div_le_iff₀ (by positivity)).mpr
  refine he.trans ?_
  rw [mul_right_comm,← mul_pow,add_mul]
  have hv := sectionVolume_nonneg u b (euclideanSpan W.val)
  have hh := rationalHeight_pos W.val
  have hh' : 0 ≤ C * rationalHeight W.val ^ ((l:ℝ)⁻¹) := by
    obtain ⟨_,e,_,_,_,hc⟩ := h
    exact (latticeCellRadius_nonneg _).trans hc
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (ht.le.trans hs') hh')
    (add_le_add_right hc _) _) (by positivity)

end
end Matrices

namespace Matrices
open Finset Real Filter
noncomputable section

variable {l : ℕ} {u : Fin (2+l) → Fin 2} {b : Body}

theorem quadraticPlane_card (hh : ∀ i,(univ.filter fun j => u j = i).card = (![2,l] : Fin 2 → ℕ) i) :
    Fintype.card (FlagEntry u) = (2+l)^2-2*l := by
  have he : Fintype.card (FlagEntry u) = flagEntryDimension ![2,l] := flagEntry_card hh
  rw [he,flagEntryDimension_eq,crossDegree_two,Fin.sum_univ_two]
  rfl

theorem quadratic_incidence_bounds (hl : 2 ≤ l)
    (hu : Monotone u) (hh : ∀ i,(univ.filter fun j => u j = i).card = (![2,l] : Fin 2 → ℕ) i)
    (hb : BinaryTail u ![2,l] b) (hs : BinaryResidues u ![2,l]) {C : ℝ} (hc : 0 < C) :
    let d := (2+l)^2-2*l
    let J := harmonicPlanes (ratWeight (sectionVolume u b))
    let I := fun T X => (quadraticIncidenceCount l b T X : ℝ)
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ D : ℝ, ∀ x : ℝ, 0 < x → x < l → ∀ᶠ T : ℝ in atTop,
      (1-ε)^(d+1)*(J (C*T^x) - ε*log (C*T^x)) ≤ I T (C*T^x)/T^d ∧
      I T (C*T^x)/T^d ≤ ε*log T+(1+ε)^d * J (C*T^x) ∧
      I T (C*T^(l:ℝ))/T^d ≤ ε*log T+(1+ε)^d*J (C*T^x)+D*(J (C*T^(l:ℝ))-J (C*T^x)) := by
  intro d J I ε hε he
  obtain ⟨B,hB,hN,hM⟩ := quadratic_tail_mass hl hb hε
  obtain ⟨Q,hQ,hq⟩ := quadratic_entry_lower hu hs hε he.le
  let R := B*C^((l:ℝ)⁻¹)
  have hr : 0 ≤ R := by unfold R; positivity
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : Fintype.card (FlagEntry u) = d := quadraticPlane_card hh
  refine ⟨(1+R+R)^d,?_⟩
  intro x hx hxl
  have hlim : Tendsto (fun T : ℝ => C*T^x) atTop atTop :=
    (tendsto_rpow_atTop hx).const_mul_atTop hc
  filter_upwards [hlim.eventually hM,hN,eventually_ge_atTop (1:ℝ),
    radius_small hc hl' hxl (by positivity : 0 ≤ (Q:ℝ)*B) hε] with T hm hn ht hr'
  have ht' : 0 < T := zero_lt_one.trans_le ht
  let s := rationalPlanes (2+l) (C*T^x)
  let t := rationalPlanes (2+l) (C*T^(l:ℝ))
  have hst : s ⊆ t := fun W hw => mem_rationalPlanes.mpr
    ((mem_rationalPlanes.mp hw).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht hxl.le) hc.le))
  let P (W : RationalPlane (2+l)) := binaryBalanced u l B W.val
  let f (W : RationalPlane (2+l)) := (quadraticPlaneCount l b T W : ℝ)/T^d
  let g (W : RationalPlane (2+l)) :=
    sectionVolume u b (euclideanSpan W.val) / rationalHeight W.val^(2+l)
  have hf (W) : 0 ≤ f W := by unfold f; positivity
  have hg (W) : 0 ≤ g W := div_nonneg (sectionVolume_nonneg ..)
    (pow_nonneg (rationalHeight_pos _).le _)
  have heq (X : ℝ) : I T X / T^d = ∑ W ∈ rationalPlanes (2+l) X, f W := by
    unfold I quadraticIncidenceCount f
    rw [Nat.cast_sum,sum_div]
  rw [heq,heq]
  refine finite_incidence_squeeze s t hst f g P (pow_nonneg (sub_nonneg.mpr he.le) _)
    (by positivity) (by positivity) hf hg ?_ ?_ ?_ ?_ ?_
  · intro W hw hp
    have hc' := hr' (rationalHeight_pos W.val) (mem_rationalPlanes.mp hw)
    rw [mul_assoc] at hc'
    have h := hq b ht' W hp hc'
    rw [hd,show T-ε*T=(1-ε)*T by ring,mul_pow] at h
    apply (le_div_iff₀ (pow_pos ht' d)).mpr
    refine le_trans (le_of_eq ?_) h
    unfold g
    rw [pow_succ]
    ring
  · intro W hw hp
    have hc' := hr' (rationalHeight_pos W.val) (mem_rationalPlanes.mp hw)
    rw [mul_assoc] at hc'
    have hs' : B * rationalHeight W.val ^ ((l:ℝ)⁻¹) ≤ ε*T :=
      (le_mul_of_one_le_left (mul_nonneg hB.le (rpow_nonneg (rationalHeight_pos _).le _))
        (by exact_mod_cast hQ : 1 ≤ (Q:ℝ))).trans hc'
    have h := quadraticPlane_upper_scaled hu b ht' le_rfl hε.le he.le W hp hs'
    rw [hd] at h
    exact h
  · intro W hw hp
    have hc' := radius_large ht' hc hl' hB.le (rationalHeight_pos _) (mem_rationalPlanes.mp hw)
    have h := quadraticPlane_upper_scaled hu b ht' (le_add_of_nonneg_right hr) hr
      (le_add_of_nonneg_left zero_le_one) W hp hc'
    rw [hd] at h
    exact h
  · exact fun r hs' hP => hm r (fun W hw => ⟨hP W hw,mem_rationalPlanes.mp (hs' hw)⟩)
  · intro r _ hP
    unfold f
    rw [← sum_div]
    apply (div_le_iff₀ (pow_pos ht' d)).mpr
    rw [mul_right_comm]
    exact hn r hP

end
end Matrices

namespace Matrices
open Finset Real Filter
open scoped Topology
noncomputable section

def quadraticLevels (l : ℕ) (k : Fin (2+l)) : Fin 2 := if k.val < 2 then 0 else 1

def quadraticVolume (l : ℕ) (b : Body) := planeAverage (sectionVolume (quadraticLevels l) b)

def quadraticDensity (l : ℕ) (b : Body) :=
  ((2+l:ℕ):ℝ) * (planeConstant (2+l) * quadraticVolume l b)

theorem quadraticLevels_pair (l : ℕ) :
    ∃ i j : Fin (2+l), i ≠ j ∧ {k | quadraticLevels l k = 0} = {i,j} := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,?_⟩
  ext i
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, quadraticLevels]
  split
  · simp only [true_iff, ← Fin.val_inj]
    omega
  · simp only [one_ne_zero,false_iff,← Fin.val_inj]
    omega

theorem quadraticVolume_intrinsic (l : ℕ) (b : Body) :
    quadraticVolume l b = ∫ W : PlaneSpace (2+l), intrinsicSectionVolume b W.carrier
      ∂planeProbability (2+l) := by
  obtain ⟨_,_,hij,hp⟩ := quadraticLevels_pair l
  exact planeAverage_intrinsic (by omega) hij hp b

theorem quadraticLevels_unique {l : ℕ} (u : Fin (2+l) → Fin 2) (hu : Monotone u)
    (hh : (univ.filter fun k => u k = 0).card = 2) :
    u = quadraticLevels l := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hh
  have hp (k) : u k = 0 ↔ k = i ∨ k = j := by
    simpa using (show k ∈ univ.filter (fun k => u k = 0) ↔ k ∈ ({i,j} : Finset _) by rw [he])
  have hm (a b) (ha : u a = 0) (hb : b ≤ a) : b = i ∨ b = j :=
    (hp b).mp (le_antisymm ((hu hb).trans_eq ha) (Fin.zero_le _))
  have hi := (hp i).mpr (.inl rfl)
  have hj := (hp j).mpr (.inr rfl)
  let a : Fin (2+l) := ⟨0,by omega⟩
  let c : Fin (2+l) := ⟨1,by omega⟩
  have ha : a.val = 0 := rfl
  have hc : c.val = 1 := rfl
  have h0 := hm i a hi (by omega)
  have h1 : c = i ∨ c = j := by
    by_cases h : c ≤ i
    · exact hm i c hi h
    · exact hm j c hj (by omega)
  funext k
  unfold quadraticLevels
  split
  · apply (hp k).mpr
    omega
  · have hk : u k ≠ 0 := by
      intro he
      have := (hp k).mp he
      omega
    omega

theorem quadraticDensity_pos {l : ℕ} (hl : 2 ≤ l) (b : Body) : 0 < quadraticDensity l b := by
  obtain ⟨_,_,hij,hp⟩ := quadraticLevels_pair l
  exact mul_pos (by positivity) (mul_pos (planeConstant_pos (by omega)) (planeAverage_section_pos
    (by omega) hij hp b))

theorem quadraticVolume_ball (l : ℕ) :
    quadraticVolume l .ball = planeBall ((2+l)^2-2*l) := by
  obtain ⟨_,_,hij,hp⟩ := quadraticLevels_pair l
  have hh : ∀ i,(univ.filter fun k => quadraticLevels l k = i).card = (![2,l] : Fin 2 → ℕ) i := by
    have h : (univ.filter fun k => quadraticLevels l k = 0).card = 2 := by
      apply card_eq_two.mpr
      refine ⟨_,_,hij,?_⟩
      ext k
      simpa using Set.ext_iff.mp hp k
    intro i
    fin_cases i
    · exact h
    · have he := card_filter_add_card_filter_not (s := univ) (fun k => quadraticLevels l k = 0)
      rw [card_univ,Fintype.card_fin,h] at he
      have hh : (fun k => ¬quadraticLevels l k = 0) = (fun k => quadraticLevels l k = 1) := by
        funext k
        exact propext (by omega)
      simp only [hh] at he
      exact Nat.add_left_cancel he
  rw [quadraticVolume,planeAverage_section_ball (by omega) hij hp,quadraticPlane_card hh]

theorem quadraticIncidence_mono (l : ℕ) (b : Body) (T : ℝ) :
    Monotone (fun X => (quadraticIncidenceCount l b T X : ℝ)) := by
  intro X Y h
  apply Nat.cast_le.mpr
  exact sum_le_sum_of_subset_of_nonneg
    (fun W hW => mem_rationalPlanes.mpr ((mem_rationalPlanes.mp hW).trans h))
    (fun _ _ _ => Nat.zero_le _)

theorem quadratic_incidence_limit {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    QuadraticIncidenceLimit l b (quadraticDensity l b) := by
  obtain ⟨u,hu,hh,hb,hs⟩ := binary_parameters (n := 2+l) ![2,l] (by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    · exact lt_of_lt_of_le (by decide : 0 < 2) hl) (by rw [Fin.sum_univ_two]; rfl) b
  have he := quadraticLevels_unique u hu (hh 0)
  subst u
  obtain ⟨i,j,hij,hp⟩ := quadraticLevels_pair l
  intro x C hx hxl hc
  exact incidence_squeeze ((2+l)^2-2*l) (l := (l:ℝ)) (K := quadraticDensity l b)
    (by positivity) hc (fun T X => (quadraticIncidenceCount l b T X : ℝ))
    (harmonicPlanes (ratWeight (sectionVolume (quadraticLevels l) b)))
    (quadraticIncidence_mono l b)
    (fun _ hx => harmonic_section_scaled (by omega) hij hp b hc hx)
    (quadratic_incidence_bounds hl hu hh hb hs hc) hx hxl

theorem quadratic_limit {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    Tendsto (fun T => (patternCount (2+l) ![2,l] b T true : ℝ) / quadraticScale l T)
      atTop (𝓝 ((2:ℝ) * (quadraticDensity l b*l) / quadraticMultiplicity l)) :=
  quadratic_limit_of_incidence hl b (quadratic_incidence_limit hl b)

theorem quadratic_ball_four :
    Tendsto (fun T => (patternCount 4 ![2,2] .ball T true : ℝ) / (T^12 * log T))
      atTop (𝓝 (60 * planeBall 12 / realZetaNat 3)) := by
  have h := quadratic_limit (l := 2) (by decide) .ball
  rw [quadraticDensity,quadraticVolume_ball,planeConstant_four] at h
  convert h using 2
  · rfl
  · norm_num [quadraticMultiplicity]
    ring

end
end Matrices

namespace Matrices
open Filter Real
open scoped Topology
noncomputable section

variable {l : ℕ}

theorem quadratic_total_limit (hl : 2 ≤ l) (b : Body) :
    Tendsto (fun T => ((quadraticIncidences hl b T).card : ℝ) / quadraticScale l T)
      atTop (𝓝 (2*(quadraticDensity l b*l))) := by
  have hr : 0 < (quadraticMultiplicity l : ℝ) := by
    unfold quadraticMultiplicity
    split <;> norm_num
  have h := (quadratic_limit hl b).mul_const (quadraticMultiplicity l : ℝ)
  rw [div_mul_cancel₀ _ hr.ne'] at h
  exact h.congr (fun T => by
    rw [quadraticIncidences_card,Nat.cast_mul,div_mul_eq_mul_div])

theorem quadratic_total_pos (hl : 2 ≤ l) (b : Body) :
    ∀ᶠ T : ℝ in atTop, 0 < (quadraticIncidences hl b T).card := by
  have hd := quadraticDensity_pos hl b
  have h := (quadratic_total_limit hl b).eventually
    (lt_mem_nhds (show (0:ℝ) < 2*(quadraticDensity l b*l) by positivity))
  filter_upwards [h] with T ht
  by_contra! hh
  simp [Nat.eq_zero_of_le_zero hh] at ht

def quadraticCoefficient (l : ℕ) (b : Body) :=
  (2:ℝ) * (quadraticDensity l b*l) / quadraticMultiplicity l

theorem quadraticCoefficient_pos {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    0 < quadraticCoefficient l b := by
  have hd := quadraticDensity_pos hl b
  have hm : 0 < (quadraticMultiplicity l : ℝ) := by
    unfold quadraticMultiplicity
    split <;> norm_num
  unfold quadraticCoefficient
  positivity

theorem quadratic_good_limit {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    Tendsto (fun T => (goodPatternCount (2+l) ![2,l] b T true : ℝ) / quadraticScale l T)
      atTop (𝓝 (quadraticCoefficient l b)) := by
  have h := (product_galois_proportion (2+l) (by decide : 1 ≤ 2) ![2,l] (by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    · exact lt_of_lt_of_le (by decide : 0 < 2) hl) (by rw [Fin.sum_univ_two]; rfl) b true).2
  have hh := h.mul (quadratic_limit hl b)
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [quadratic_total_pos hl b] with T ht
  rw [quadraticIncidences_card] at ht
  have hp : 0 < patternCount (2+l) ![2,l] b T true := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at ht
    exact (lt_irrefl _ ht)
  have hh : 0 < (patternCount (2+l) ![2,l] b T true : ℝ) := Nat.cast_pos.mpr hp
  rw [div_mul_div_cancel₀ hh.ne']

theorem quadratic_remainder_limit {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    Tendsto (fun T => ((reducibleCount (2+l) b T : ℝ) - eigenvalueCount (2+l) b T) /
      quadraticScale l T) atTop (𝓝 (quadraticCoefficient l b)) := by
  have h := quadratic_galois_proportion (n := 2+l) (by omega) b
  rw [show 2+l-2 = l by omega] at h
  have hh := (quadratic_good_limit hl b).div h one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with T ht
  have hp : (goodPatternCount (2+l) ![2,l] b T true : ℝ) ≠ 0 := by
    intro he
    change (_:ℝ) < _ / _ at ht
    rw [he,zero_div] at ht
    exact (lt_irrefl _ ht)
  rw [Pi.div_apply,div_div_div_cancel_left' _ _ hp]

theorem quadratic_remainder_ball_four :
    Tendsto (fun T => ((reducibleCount 4 .ball T : ℝ) - eigenvalueCount 4 .ball T) /
      (T^12 * log T)) atTop (𝓝 (60 * planeBall 12 / realZetaNat 3)) := by
  have h := quadratic_remainder_limit (l := 2) (by decide) .ball
  rw [quadraticCoefficient,quadraticDensity,quadraticVolume_ball,planeConstant_four] at h
  convert h using 2
  · rfl
  · norm_num [quadraticMultiplicity]
    ring

theorem quadratic_galois_rate {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      |1 - (goodPatternCount (2+l) ![2,l] b T true : ℝ) /
        ((reducibleCount (2+l) b T : ℝ) - eigenvalueCount (2+l) b T)| ≤
        C * exp (-a*sqrt (log T)) := by
  let n := 2+l
  let k : Fin 2 → ℕ := ![2,l]
  have hk : ∀ i, 1 ≤ k i := by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    · exact lt_of_lt_of_le (by decide : 0 < 2) hl
  have hs : ∑ i,k i = n := by rw [Fin.sum_univ_two]; rfl
  obtain ⟨A,a,hA,ha,hU⟩ := bad_pattern_rate n (by decide : 1 ≤ 2) k hk hs b
  obtain ⟨B,hB,hR⟩ := quadratic_remainder_bound (n := n) (by unfold n;omega) b
  have hnl : n-2 = l := by unfold n; omega
  rw [hnl] at hR
  let K := quadraticCoefficient l b / 2
  have hp := quadraticCoefficient_pos hl b
  have hk' : 0 < K := half_pos hp
  refine ⟨(A+B)/K,a,by positivity,ha,?_⟩
  filter_upwards [hU,eventually_gt_atTop (2:ℝ),
    (quadratic_remainder_limit hl b).eventually (lt_mem_nhds (half_lt_self hp)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (a^2))] with T hT ht hq hlog
  let R := (reducibleCount n b T : ℝ)-eigenvalueCount n b T
  let G := (goodPatternCount n k b T true : ℝ)
  let d := (2+l)^2-2*l
  let E := exp (-a*sqrt (log T))
  have ht0 : 0 < T := by linarith
  have ht' := log_pos (by linarith : 1 < T)
  have hc : 0 < quadraticScale l T := mul_pos (pow_pos ht0 _) ht'
  have hr : K * quadraticScale l T ≤ R := ((lt_div_iff₀ hc).mp hq).le
  have hr' : 0 < R := (mul_pos hk' hc).trans_le hr
  have hg : G ≤ R := by
    unfold R G
    rw [← Nat.cast_sub (eigenvalueCount_le_reducibleCount (by unfold n;omega) b T)]
    exact Nat.cast_le.mpr ((good_pattern_bounds n k b T true).1.trans (hR ht.le).1)
  have hbad : R ≤ G + (badPatternCount n k b T : ℝ) + B*T^(n^2+3-2*n)*log T := by
    unfold R G
    rw [← Nat.cast_sub (eigenvalueCount_le_reducibleCount (by unfold n;omega) b T)]
    refine (hR ht.le).2.trans (add_le_add_left ?_ _)
    rw [← good_pattern_irreducible n k hk b T]
    exact_mod_cast (good_pattern_bounds n k b T false).2
  have hlog' : 1 ≤ T*E := by
    have hh := (le_sqrt_of_sq_le hlog)
    have he : 0 ≤ log T + -a*sqrt (log T) := by
      nlinarith [sq_sqrt ht'.le, sqrt_nonneg (log T)]
    have hi := one_le_exp_iff.mpr he
    rwa [exp_add,exp_log ht0] at hi
  have hd : n^2+3-2*n+1 = d := by
    unfold d n
    have : 2*l+1 ≤ (2+l)^2 := by nlinarith
    omega
  have h1 : B*T^(n^2+3-2*n)*log T ≤ B*quadraticScale l T*E := by
    refine le_trans (le_mul_of_one_le_right (by positivity) hlog') ?_
    unfold quadraticScale
    change _ ≤ B * (T^d*log T)*E
    rw [← hd,pow_succ]
    exact le_of_eq (by ring)
  have h2 : (badPatternCount n k b T : ℝ) ≤ A*quadraticScale l T*E := by
    unfold k at hT
    rw [crossDegree_two,show 2-1 = (1:ℕ) by decide,pow_one,mul_assoc A] at hT
    exact hT
  have h3 : R-G ≤ (A+B)*quadraticScale l T*E := by linarith
  change |1-G/R| ≤ (A+B)/K*E
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr').mpr hg)),← div_self hr'.ne',← sub_div]
  apply (div_le_iff₀ hr').mpr
  refine h3.trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (by unfold E;positivity))
  field_simp

end
end Matrices
