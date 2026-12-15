module

public import Matrices.SylvesterDecay

@[expose] public section


namespace Matrices
open Finset Filter

abbrev ShiftPair (k l : ℕ) := Matrix (Fin k) (Fin k) ℤ × Matrix (Fin l) (Fin l) ℤ

def pairBox {k l : ℕ} (L : ℕ) (u : ShiftPair k l) : Prop :=
  (∀ i j, (u.1 i j).natAbs ≤ L) ∧ (∀ i j, (u.2 i j).natAbs ≤ L)

/-- Count small determinants uniformly in the integer box. Lift each pair
to arbitrary extra blocks to reuse the coordinates from the order sieve. -/
theorem sylvester_small_det_count {k l L : ℕ} (hl : 0 < l)
    {R : ℝ} (hR : 0 < R) (s : Finset (ShiftPair k l))
    (hs : ∀ u ∈ s, pairBox L u ∧ ((sylvesterMatrix u.1 u.2).det.natAbs:ℝ) < R^(k*l)) :
    s.card * (L+1)^(k*l) ≤ (4*L+1)^shiftDim k l * (k*l * (2*⌈R⌉₊+1)) := by
  classical
  let Z := Fintype.piFinset fun _ : Fin k => Fintype.piFinset fun _ : Fin l => Icc (0:ℤ) (L:ℤ)
  have hc : Z.card = (L+1)^(k*l) := by
    have hh : (Icc (0:ℤ) (L:ℤ)).card = L+1 := by rw [Int.card_Icc]; omega
    simp [Z,Fintype.card_piFinset,hh,← pow_mul,Nat.mul_comm]
  let e : (ShiftPair k l × (Fin k → Fin l → ℤ)) ↪ ShiftTriple k l :=
    ⟨fun p => (p.1.1,p.1.2,Matrix.of p.2),by
      rintro ⟨⟨b,c⟩,z⟩ ⟨⟨b',c'⟩,z'⟩ h
      simp only [Prod.mk.injEq,Matrix.of.injective.eq_iff] at h
      rw [h.1,h.2.1,h.2.2]⟩
  let S := (s ×ˢ Z).map e
  have hh : S.card = s.card * (L+1)^(k*l) := by rw [card_map,card_product,hc]
  rw [← hh]
  apply sylvester_triple_small_det_count hl hR
  intro u hu
  obtain ⟨⟨p,z⟩,hz,rfl⟩ := mem_map.mp hu
  obtain ⟨hp,hz⟩ := mem_product.mp hz
  obtain ⟨⟨hb,hc⟩,h⟩ := hs p hp
  refine ⟨⟨hb,hc,?_⟩,h⟩
  intro i j
  change (z i j).natAbs ≤ L
  have := mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j)
  change (0:ℤ) ≤ z i j ∧ z i j ≤ L at this
  omega

theorem sylvester_pair_small_det (k l : ℕ) (hm : 0 < k*l)
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset (ShiftPair k l),
    (∀ u ∈ s, pairBox ⌈A*T⌉₊ u ∧ ((sylvesterMatrix u.1 u.2).det.natAbs:ℝ) < η*T^(k*l)) →
    (s.card:ℝ) ≤ δ * T^(k*k+l*l) := by
  let C := 4*A+5
  let D := shiftDim k l
  let m := k*l
  have hC : 0 < C := by unfold C; linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let ρ := δ / (C^D*m*5)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ * (C^D*m*5) = δ := div_mul_cancel₀ _ (by positivity)
  have hl := Nat.pos_of_mul_pos_left hm
  have hd : D+1 = k*k+l*l+k*l := by
    unfold D
    rw [shiftDim_eq k l hl]
    have := Nat.mul_pos hl hl
    omega
  refine ⟨ρ^m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/ρ)]
    with T hT h0
  intro s hs
  have hT0 : 0 < T := by linarith
  let L := ⌈A*T⌉₊
  let N := 4*L+1
  have hL : A*T ≤ (L:ℝ) := Nat.le_ceil _
  have hL' : (L:ℝ) < A*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : T ≤ (L:ℝ)+1 := by nlinarith
  have hN' : (N:ℝ) ≤ C*T := by unfold C N; push_cast; linarith
  have hR : 0 < ρ*T := by positivity
  have hg := sylvester_small_det_count (L := L) hl hR s
    (fun u hu => ⟨(hs u hu).1,by rw [mul_pow]; exact (hs u hu).2⟩)
  have h1 : 2*(⌈ρ*T⌉₊:ℝ)+1 ≤ 5*(ρ*T) := by
    linarith [Nat.ceil_lt_add_one hR.le,(div_le_iff₀ hρ).mp h0]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<T^(k*l) by positivity)
  calc
    _ ≤ (s.card:ℝ)*((L:ℝ)+1)^(k*l) := by gcongr
    _ ≤ (N:ℝ)^D * ((m:ℝ)*(2*(⌈ρ*T⌉₊:ℝ)+1)) := by exact_mod_cast hg
    _ ≤ (C*T)^D * ((m:ℝ)*(5*(ρ*T))) := by gcongr
    _ = (ρ*(C^D*m*5))*T^(D+1) := by rw [pow_succ,mul_pow]; ring
    _ = _ := by rw [hρ',hd,pow_add,mul_assoc]

end Matrices
