module

public import Matrices.SmallDet
public import Matrices.SylvesterTriple
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


namespace Matrices
open Filter

theorem sylvester_sieve_budget (b : ℕ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ j : ℕ, 0 < j ∧ ∀ A M : ℝ, ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, T ≤ (N:ℝ) →
      (N:ℝ) ≤ A*T → ∃ K : ℕ, 0 < K ∧ M ≤ (K:ℝ) ∧ K^2 ≤ N ∧ N ≤ K^j ∧
        (((K^2)^b+1:ℕ):ℝ) ≤ η*T^ε := by
  let α := min (1/2:ℝ) (ε/(4*((b:ℝ)+1)))
  have ha : 0 < α := by unfold α; positivity
  have ha1 : α * 2 ≤ 1 := by linarith [show α ≤ 1/2 from min_le_left _ _]
  have ha2 : α * 2 * b ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*((b:ℝ)+1))).mp
      (show α ≤ ε/(4*((b:ℝ)+1)) from min_le_right _ _)
    linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (2/α)
  have hj' := (div_lt_iff₀ ha).mp hj
  have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2/α) hj
  refine ⟨2*j,by positivity,?_⟩
  intro A M
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop A,
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (max 4 (M+1))),
    (tendsto_rpow_atTop (half_pos hε)).eventually (eventually_ge_atTop (2/η))]
    with T hT hTA hM hηT
  intro N hN hNA
  have hT0 : 0 < T := by linarith
  let K := ⌊T^α⌋₊
  have hK : (K:ℝ) ≤ T^α := Nat.floor_le (by positivity)
  have hK' : T^α < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hK0 : (2:ℝ) ≤ K := by linarith [(le_max_left _ _).trans hM]
  have hK2 : T^α ≤ (K:ℝ)^2 := by nlinarith
  refine ⟨K,by exact_mod_cast (show (0:ℝ)<K by linarith),by linarith [(le_max_right _ _).trans hM],?_,?_,?_⟩
  · have H : (K:ℝ)^2 ≤ N := calc
      _ ≤ (T^α)^2 := by gcongr
      _ = T^(α*2) := by rw [← Real.rpow_mul_natCast hT0.le]; norm_num
      _ ≤ T^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT ha1
      _ ≤ N := by simpa
    exact_mod_cast H
  · have H : (N:ℝ) ≤ (K:ℝ)^(2*j) := calc
      _ ≤ A*T := hNA
      _ ≤ T^2 := by nlinarith
      _ = T^ (2:ℝ) := by norm_num
      _ ≤ T^(α*j) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = (T^α)^j := Real.rpow_mul_natCast hT0.le _ _
      _ ≤ ((K:ℝ)^2)^j := by gcongr
      _ = _ := (pow_mul _ _ _).symm
    exact_mod_cast H
  · have H : ((K:ℝ)^2)^b ≤ T^(ε/2) := calc
      _ ≤ ((T^α)^2)^b := by gcongr
      _ = T^(α*2*b) := by rw [Real.rpow_mul_natCast hT0.le, ← Real.rpow_mul_natCast hT0.le α]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT ha2
    push_cast
    have h1 := Real.one_le_rpow hT (half_pos hε).le
    have h2 := (div_le_iff₀ hη).mp hηT
    calc
      _ ≤ 2*T^(ε/2) := by linarith
      _ ≤ (T^(ε/2)*η)*T^(ε/2) := by gcongr
      _ = _ := by rw [mul_comm _ η,mul_assoc,← Real.rpow_add hT0,add_halves]
end Matrices
namespace Matrices
open Filter

theorem sylvester_triple_large_det (k l : ℕ) (hm : 0 < k*l)
    {A η ε δ : ℝ} (hA : 1 ≤ A) (hη : 0 < η) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset (ShiftTriple k l),
    (∀ u ∈ s, tripleBox ⌈A*T⌉₊ u ∧ η*T^(k*l) ≤ ((sylvesterMatrix u.1 u.2.1).det.natAbs:ℝ) ∧
      ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ T^(((k*l:ℕ):ℝ)-ε) ∧
        ∃ X : Matrix (Fin k) (Fin l) ℤ, X * u.2.1 - u.1 * X = d • u.2.2) →
    (s.card:ℝ) ≤ δ * T^(k*k+l*l+k*l) := by
  let b := (k*l+1).choose 2
  obtain ⟨j,hj,h⟩ := sylvester_sieve_budget b hη hε
  obtain ⟨c,N₀,hc⟩ := sylvester_triple_count k l j hm hj
  let D := k*k+l*l+k*l
  let C := 4*A+5
  filter_upwards [h C (c*C^D/δ),eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N₀:ℝ)]
    with T hh hT h0
  intro s hs
  have hT0 : 0 < T := by linarith
  let L := ⌈A*T⌉₊
  let N := 4*L+1
  have hL : A*T ≤ (L:ℝ) := Nat.le_ceil _
  have hL' : (L:ℝ) < A*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : T ≤ (N:ℝ) := by unfold N; push_cast; nlinarith
  have hN' : (N:ℝ) ≤ C*T := by unfold C N; push_cast; linarith
  obtain ⟨K,hK,hM,hk,hn,hq⟩ := hh N hN hN'
  let Q := (K^2)^b+1
  have hs' : ∀ u ∈ s, tripleBox L u ∧ smallOrder Q u := by
    intro u hu
    obtain ⟨hb,hd,d,hd0,hd',hX⟩ := hs _ hu
    refine ⟨hb,d,hd0,?_,hX⟩
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ T^(((k*l:ℕ):ℝ)-ε)*(η*T^ε) := mul_le_mul hd' hq (by positivity) (by positivity)
      _ = η*T^(k*l) := by
        rw [mul_left_comm,← Real.rpow_add hT0,sub_add_cancel,Real.rpow_natCast]
      _ ≤ _ := hd
  have hg := hc hK (show N₀ ≤ N by exact_mod_cast h0.trans hN) hk hn
    (show (K^2)^b < Q by exact Nat.lt_succ_self _) s hs'
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<K by positivity)
  calc
    _ ≤ (c:ℝ)*(N:ℝ)^D := by exact_mod_cast hg
    _ ≤ (c:ℝ)*(C*T)^D := by gcongr
    _ = (c*C^D)*T^D := by rw [mul_pow,mul_assoc]
    _ ≤ ((K:ℝ)*δ)*T^D := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hM) (by positivity)
    _ = _ := by unfold D; ring

end Matrices
namespace Matrices
open Finset Polynomial
theorem sylvester_triple_small_det_count {k l L : ℕ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) (s : Finset (ShiftTriple k l))
    (hs : ∀ u ∈ s, tripleBox L u ∧ ((sylvesterMatrix u.1 u.2.1).det.natAbs:ℝ) < R^(k*l)) :
    s.card ≤ (4*L+1)^shiftDim k l * (k*l * (2*⌈R⌉₊+1)) := by
  classical
  let S := Icc (-(2*L:ℤ)) (2*L)
  let a := -(2*L:ℤ)
  let A := Fintype.piFinset fun _ : Fin (shiftDim k l) => S
  let I := Icc a (a+(↑(4*L+1:ℕ):ℤ))
  let t (x : Fin (shiftDim k l) → ℤ) := I.filter (fun b => shiftTriple x b ∈ s)
  have hsub : s ⊆ A.biUnion (fun x => (t x).image (shiftTriple x)) := by
    intro u hu
    obtain ⟨x,hx,b,hb,rfl⟩ := shiftTriple_surj hl u (hs u hu).1
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hu⟩,rfl⟩⟩
  have hc : A.card = (4*L+1)^shiftDim k l := by
    have hh : S.card = 4*L+1 := by unfold S; rw [Int.card_Icc]; omega
    simp [A,Fintype.card_piFinset,hh]
  rw [← hc,← smul_eq_mul,← Finset.sum_const]
  refine le_trans (card_le_card hsub) (card_biUnion_le.trans (sum_le_sum ?_))
  intro x _
  let M := sylvesterMatrix (shiftB x) (shiftD x)
  let φ := Int.castRingHom ℂ
  have hd : (orderPoly (M.map φ)).natDegree = k*l := by
    rw [orderPoly_degree]; simp [Nat.mul_comm]
  refine card_image_le.trans ((card_le_card ?_).trans (card_small_eval
    (orderPoly_monic (M.map φ)) hd hR I))
  intro b hb
  obtain ⟨hI,hu⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hI,?_⟩
  rw [orderPoly_map,eval_map,show (b:ℂ) = φ b by rfl,eval₂_at_apply,orderPoly_eval]
  have hh := (hs _ hu).2
  simp only [shiftTriple,sylvesterMatrix_shift] at hh
  change ‖((↑((M+b • (1 : Matrix _ _ ℤ)).det)) : ℂ)‖ < _
  rw [Complex.norm_intCast]
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hh
  exact hh
end Matrices
