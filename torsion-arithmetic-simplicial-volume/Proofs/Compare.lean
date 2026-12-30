module

public import Proofs.Cost

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F X : Type*} [DecidableEq F] {p P J V N k : ℕ} [hp : Fact p.Prime]
    {B : Matrix X F ℤ} {w : X → ℤ}

theorem above_modular (l : J < P) (h : 2 ≤ P) (b : Boundary P J B)
    (e : Least B w (ZMod p) N) (v : Least B w ℚ V) (t : D P J N < (p:ℤ)) :
    V ≤ N ∧ Optimum B w ℤ_[p] (N:ℝ) ∧ Optimum B w ℚ_[p] (N:ℝ) := by
  obtain ⟨s,x,hx⟩ := e.1
  obtain ⟨y,hc,r⟩ := lift_prime hp.out l h b (by simpa using t) hx.1
  obtain ⟨⟨a,u⟩,⟨z,o⟩⟩ := normalize (p:=p) hc (by rw [r]; exact hx)
  have := size_lower l h N
  exact ⟨by simpa using v.2 s a u, attain e (by omega) z o (Fintype.card_fin _)⟩

theorem above_rational (l : J < P) (h : 2 ≤ P) (b : Boundary P J B)
    (e : Least B w (ZMod p) N) (v : Least B w ℚ V) (t : D P J (V-1) < (p:ℤ)) :
    V ≤ N ∧ Lower B w ℤ_[p] (V:ℝ) ∧ Lower B w ℚ_[p] (V:ℝ) := by
  have n : V ≤ N := by
    by_contra g
    have d := (ascending l h).monotone (show N ≤ V-1 by omega)
    exact g (above_modular l h b e v (d.trans_lt t)).1
  have u : Lower B w ℤ_[p] (V:ℝ) := Lower.weaken (integral_lower e) (by exact_mod_cast n)
  have j := size_lower l h (V-1)
  exact ⟨n,u,rational_lower u (by exact_mod_cast (show V ≤ p by omega))⟩

theorem gap_of_units (l : J < P) (h : 2 ≤ P) (b : Boundary P J B)
    (e : ∀ {I : Type} [Fintype I] (s : I → X) (x : I → ℤ_[p]), Fundamental B w s x →
      ∃ S : Finset I, N ≤ S.card ∧ ∑ i ∈ S, ‖x i‖ = S.card)
    (t : D P J N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → X) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental B w s x) ∨
    Lower B w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) := by
  classical
  by_cases a : Lower B w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ)))
  · exact .inr a
  left
  unfold Lower at a
  push Not at a
  obtain ⟨I,inst,s,x,f,c⟩ := a
  obtain ⟨S,hS,v⟩ := e s x f
  have m : (S.card:ℝ) ≤ ∑ i, ‖x i‖ := by
    rw [←v]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => norm_nonneg _)
  have pc : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have r : (p:ℝ)^(-(k:ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ pc (show -(k:ℤ) ≤ 0 by omega)
  have j : S.card = N := by
    by_contra q
    have j : (N:ℝ)+1 ≤ S.card := by exact_mod_cast (show N+1 ≤ S.card by omega)
    linarith
  have g : ∀ i ∉ S, PadicInt.toZModPow (k+1) (x i) = 0 := by
    intro i hi
    have q : ∑ j ∈ insert i S, ‖x j‖ ≤ ∑ j, ‖x j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => norm_nonneg _)
    rw [Finset.sum_insert hi,v,j] at q
    exact small_norm k _ (by linarith)
  have a := (f.map (PadicInt.toZModPow (k+1))).retain (S:=S) g
  let φ : ZMod (p^(k+1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) _
  obtain ⟨y,hc,q⟩ := lift_closed hp.out l h b (by simpa [j] using t) a.1 φ
  have v' : Fundamental B w (fun i : S => s i) (fun i => (y i : ZMod p)) := by
    rw [q]
    exact a.map φ
  obtain ⟨z,hz⟩ := (normalize hc v').2
  exact ⟨↥S,_,_,z,by simpa using j,hz⟩

theorem gap (l : J < P) (h : 2 ≤ P) (b : Boundary P J B)
    (e : Least B w (ZMod p) N) (t : D P J N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → X) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental B w s x) ∨
    Lower B w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) := by
  refine gap_of_units l h b ?_ t
  intro I _ s x f
  obtain ⟨S,r,u,_⟩ := reduction e x f
  exact ⟨S,r,u⟩

end BoundaryMinors
