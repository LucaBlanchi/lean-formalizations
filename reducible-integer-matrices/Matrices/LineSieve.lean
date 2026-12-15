module

public import Matrices.LineEntryChart

@[expose] public section


namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real
noncomputable section

def lineSizes (n : ℕ) : Fin 2 → ℕ := ![1,n-1]

def lineSieveCost (n : ℕ) : ℝ :=
  ((∏ i,(lineSizes n i).factorial : ℕ) : ℝ) *
    volume.real (closedBall (0 : EuclideanSpace ℝ (FlagEntry (flagLevel (lineSizes n)))) 1) *
    2^(n^2-n+1)

theorem lineSieveCost_nonneg (n : ℕ) : 0 ≤ lineSieveCost n := by
  unfold lineSieveCost
  positivity

theorem bad_line_matrix_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T : ℝ}, 0 < S →
      16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S →
      ∀ v : Fin n → ℤ, PrimitiveVector v →
      S ^ ((1:ℝ)/4) * (lineCellFactor n * orthogonalLastMinimum v) ≤ T →
      ∀ s : Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ A ∈ s, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ A ∈ s, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ A ∈ s, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      s.Finite ∧ (s.ncard : ℝ) ≤ lineSieveCost n * T^(n^2-n+1) *
        exp (-c * sqrt (log S)) / ‖euclideanIntVector v‖^n := by
  let m := lineSizes n
  have hm : m 0 = 1 := rfl
  have hm' : ∑ i,m i = n := by
    rw [Fin.sum_univ_two]
    change 1 + (n-1) = n
    omega
  obtain ⟨c,hc,h⟩ := flag_bad_entry_upper m
  refine ⟨c,hc,fun {S T} hS hl v hv ht s hs hb ha => ?_⟩
  obtain ⟨e,f,hd,hr,hf,he⟩ := line_entry_chart hn m hm hm' v hv
  have hi : Set.InjOn f s := hf.mono (show s ⊆ {A | ∃ k : ℤ,A *ᵥ v = k • v} from hs)
  have ht' := (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hS.le ((1:ℝ)/4))).trans ht
  obtain ⟨hfin,hu⟩ := h hS hl e ht' (f '' s) (by
    rintro _ ⟨A,hA,rfl⟩
    exact (he A (hs A hA)).1.trans_le (hb A hA)) (by
    rintro _ ⟨A,hA,rfl⟩ hg
    exact ha A hA ((he A (hs A hA)).2 hg))
  have hdim : Fintype.card (FlagEntry (flagLevel m)) = n^2-n+1 :=
    (line_entry_card m hm).trans (congrArg (fun x : ℕ => x^2-x+1) hm')
  rw [hi.ncard_image,hd,hdim,mul_pow] at hu
  refine ⟨hfin.of_finite_image hi,hu.trans_eq ?_⟩
  unfold lineSieveCost
  dsimp only [m]
  ring

theorem int_vector_shell_card {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (V : Finset (Fin n → ℤ)) (hv : ∀ v ∈ V, ‖euclideanIntVector v‖ ≤ 2*R) :
    (V.card : ℝ) ≤ (5*R)^n := by
  classical
  let f : (Fin n → ℤ) ↪ Matrix (Fin n) Unit ℤ :=
    ⟨entryColumn,fun _ _ h => funext (fun i => congrArg (fun Y : Matrix (Fin n) Unit ℤ => Y i ()) h)⟩
  have hh := matrix_residue_box_card 1 (by decide) 0 (V.map f)
    (fun _ _ => 2*R) (by intros; positivity) (by
      intro A hA i j
      obtain ⟨v,hv',rfl⟩ := Finset.mem_map.mp hA
      change |(v i : ℝ)| ≤ _
      have hm := PiLp.norm_apply_le (euclideanIntVector v) i
      rw [Real.norm_eq_abs,show euclideanIntVector v i = (v i : ℝ) from castRealVec_apply v i] at hm
      exact hm.trans (hv v hv')) (fun _ _ => Subsingleton.elim _ _)
  simp only [Finset.card_map,Fintype.card_unit,pow_one,Nat.cast_one,div_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at hh
  exact hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)

theorem sieve_small_minimum {S ρ T C M : ℝ} (hS : 0 < S) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hCS : C ≤ S ^ ((1:ℝ)/4)) (hM : M ≤ ρ * sqrt S) (ht : ρ * S ≤ T) :
    S ^ ((1:ℝ)/4) * (C * M) ≤ T := by
  have hh : S ^ ((1:ℝ)/4) * S ^ ((1:ℝ)/4) = sqrt S := by
    rw [← Real.rpow_add hS,sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ S ^ ((1:ℝ)/4) * (C * (ρ * sqrt S)) := by gcongr
    _ ≤ S ^ ((1:ℝ)/4) * (S ^ ((1:ℝ)/4) * (ρ * sqrt S)) := by gcongr
    _ = ρ * S := by rw [← mul_assoc,hh]; nlinarith [congrArg (fun x => ρ*x) (Real.sq_sqrt hS.le)]
    _ ≤ _ := ht

theorem bad_line_shell {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ * S ≤ T →
      16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S →
      lineCellFactor n ≤ S ^ ((1:ℝ)/4) →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ ρ * sqrt S) →
      ∀ s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ v ∈ V, ∀ A ∈ s v, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      (∑ v ∈ V, ((s v).ncard : ℝ)) ≤
        5^n * lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S)) := by
  obtain ⟨c,hc,h⟩ := bad_line_matrix_bound hn
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl hC V hv hV hM s hs hb ha => ?_⟩
  let Y := lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S))
  have hT := (mul_nonneg hρ hS.le).trans ht
  have hY : 0 ≤ Y := by have := lineSieveCost_nonneg n; unfold Y; positivity
  have hR' := zero_lt_one.trans_le hR
  have hh (v) (hmem : v ∈ V) : ((s v).ncard : ℝ) ≤ Y / R^n := by
    have hu := h hS hl v (hv v hmem) (sieve_small_minimum hS hρ (lineCellFactor_nonneg _) hC
      (hM v hmem) ht) (s v) (hs v hmem) (hb v hmem) (ha v hmem)
    exact hu.2.trans (div_le_div_of_nonneg_left hY (by positivity)
      (pow_le_pow_left₀ hR'.le (hV v hmem).1 n))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (int_vector_shell_card hR V (fun v h => (hV v h).2))
    (div_nonneg hY (by positivity))).trans_eq ?_
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_pos hR' n).ne']
  unfold Y
  ring

end
end Matrices
