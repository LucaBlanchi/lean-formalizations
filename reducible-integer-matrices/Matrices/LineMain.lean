module

public import Matrices.JointGaloisEquiv
public import Matrices.LineAsymptotic
public import Matrices.OrthogonalMoment
public import Matrices.RemainderUpper
public import Matrices.ShortEigenline

@[expose] public section


namespace Matrices
open Real Finset Polynomial
noncomputable section

/-- In dimensions two and three a reducible characteristic polynomial has a linear factor. -/
theorem reducible_eq_eigenvalue {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) (b : Body) (T : ℝ) :
    reducibleCount n b T = eigenvalueCount n b T := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he : splitCount (n+1) b T = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro A h
    obtain ⟨k,hk,_⟩ := smaller_split (mem_family.mp h).2
    have := mem_Icc.mp hk
    omega
  have h := remainder_le n hn b T
  rw [he,Icc_eq_empty_of_lt (by omega : (n+1)/2 < 2),sum_empty] at h
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero h))
    (eigenvalueCount_le_reducibleCount hn b T)

theorem reducible_eigenvalue_gap {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ((reducibleCount n b T - eigenvalueCount n b T : ℕ) : ℝ) ≤ C*T^(n^2-n+1) := by
  by_cases hu : n ≤ 3
  · exact ⟨0, le_rfl, fun {T} _ => by simp [reducible_eq_eigenvalue (by omega) hu b T]⟩
  obtain ⟨C,hC,h⟩ := reducible_without_eigenvalue_upper (show 4 ≤ n by omega) b
  refine ⟨C,hC.le,fun {T} ht => (h ht).trans ?_⟩
  have ht' : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hp : n^2+4-2*n+1 ≤ n^2-n+1 := by
    have : 2*n ≤ n^2 := by nlinarith
    omega
  calc
    _ ≤ C*T^(n^2+4-2*n)*T := mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos ht0).trans (by linarith)) (by positivity)
    _ = C*T^(n^2+4-2*n+1) := by rw [pow_succ T (n^2+4-2*n),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' hp) hC.le

/-- The factorisation and Galois action required in Theorem 1. -/
def LineFactorization (n : ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin 2 → ℚ[X], (f 0).Monic ∧ (f 0).natDegree = 1 ∧
    (f 1).Monic ∧ (f 1).natDegree = n-1 ∧ Irreducible (f 1) ∧ p = f 0 * f 1 ∧
    RationalFullGalois ![1,n-1] f

theorem FullLineGalois.lineFactorization {n : ℕ} (hn : 3 ≤ n)
    {p : ℚ[X]} (h : FullLineGalois n p) : LineFactorization n p := by
  obtain ⟨f,hf,hd,hg,he,hc,hs⟩ := h
  have hmf : ∀ i,(f i).Monic ∧ (f i).natDegree = (![1,n-1] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i
    · exact ⟨hf,hd⟩
    · exact ⟨hg,he⟩
  exact ⟨f,hf,hd,hg,he,hs.irreducible hmf 1 (show 0 < n-1 by omega),hc,hs⟩

def exceptionalLineCount (n : ℕ) (b : Body) (T : ℝ) : ℕ :=
  (family b T (fun A : Mat n => ¬Irreducible A.charpoly ∧
    ¬LineFactorization n A.charpoly)).card

theorem exceptionalLineCount_le {n : ℕ} (hn : 3 ≤ n) (b : Body) {T : ℝ} (ht : 1 ≤ T) :
    (exceptionalLineCount n b T : ℝ) ≤
      ((reducibleCount n b T - eigenvalueCount n b T : ℕ) : ℝ) + lineBadTotal n b T := by
  classical
  let S := family b T (fun A : Mat n => ¬ Irreducible A.charpoly ∧
    ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ))
  let U := (eigenFamily n b T).filter (fun A => ¬ FullLineGalois n A.charpoly)
  have hsub : exceptionalLineCount n b T ≤ S.card + U.card := by
    refine le_trans (b := (S ∪ U).card) (card_le_card ?_) (card_union_le _ _)
    intro A h
    obtain ⟨hA,hR,hF⟩ := mem_family.mp h
    by_cases hz : ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_family.mpr ⟨hA,hz⟩,
        fun hg => hF (hg.lineFactorization hn)⟩))
    · exact mem_union.mpr (.inl (mem_family.mpr ⟨hA,hR,hz⟩))
  have hbad : U.card ≤ ∑ v ∈ lineCutoffVectors n T, (badLineFamily b T v).card := by
    unfold badLineFamily
    rw [lineFamily_sum]
    refine le_trans (b := ∑ _A ∈ U,(1 : ℕ)) (by simp) ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show U ⊆ eigenFamily n b T from filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro A ha
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    rw [ite_eq_left hg]
    exact le_trans (by decide : 1 ≤ 2) (lineFiber_card hn ht ha).1
  have he : S.card = reducibleCount n b T - eigenvalueCount n b T :=
    card_reducible_without_integer_root (by omega) b T
  rw [he] at hsub
  have h := hsub.trans (Nat.add_le_add_left hbad _)
  unfold lineBadTotal
  exact_mod_cast h

end
end Matrices

namespace Matrices
open Polynomial NumberField

/-- The factorisation in Theorem 1 has the natural full symmetric action on the
roots of the nonlinear factor. The rational linear root contributes no permutations. -/
theorem LineFactorization.symmetric {n : ℕ} {p : ℚ[X]} (h : LineFactorization n p) :
    let K := p.SplittingField
    ∃ (l g : ℚ[X]) (a : Fin (n-1) → K) (e : Gal(K/ℚ) ≃* Equiv.Perm (Fin (n-1))),
      l.Monic ∧ l.natDegree = 1 ∧ g.Monic ∧ g.natDegree = n-1 ∧ Irreducible g ∧
      p = l*g ∧ Function.Injective a ∧ (∀ j,aeval (a j) g = 0) ∧
      ∀ (σ : Gal(K/ℚ)) j, σ (a j) = a (e σ j) := by
  classical
  obtain ⟨f,hf,hd,hg,he,hi,hc,hs⟩ := h
  have hp : p = ∏ i,f i := by rw [Fin.prod_univ_two,hc]
  clear hc
  subst p
  let m : Fin 2 → ℕ := ![1,n-1]
  have hmf : ∀ i,(f i).Monic ∧ (f i).natDegree = m i := by
    intro i
    fin_cases i
    · exact ⟨hf,hd⟩
    · exact ⟨hg,he⟩
  obtain ⟨a,e,ha,hr,hσ⟩ := hs.mulEquiv hmf
  let φ : (∀ i,Equiv.Perm (Fin (m i))) →* Equiv.Perm (Fin (m 1)) :=
    { toFun := fun u => u 1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Bijective φ := by
    constructor
    · intro u v huv
      funext i
      fin_cases i
      · change (u 0 : Equiv.Perm (Fin 1)) = v 0
        apply Equiv.ext
        intro j
        exact @Subsingleton.elim (Fin 1) inferInstance _ _
      · exact huv
    · intro u
      exact ⟨Function.update (1 : ∀ i,Equiv.Perm (Fin (m i))) 1 u,Function.update_self (β := fun i => Equiv.Perm (Fin (m i))) (1 : Fin 2) u 1⟩
  refine ⟨f 0,f 1,a 1,e.trans (MulEquiv.ofBijective φ hφ),hf,hd,hg,he,hi,
    Fin.prod_univ_two f,?_,hr 1,fun σ => hσ σ 1⟩
  intro i j hij
  have heq := ha (a₁ := ⟨1,i⟩) (a₂ := ⟨1,j⟩) hij
  exact Fin.ext (congrArg (fun x : Σ t, Fin (m t) => x.2.val) heq)

end Matrices

namespace Matrices
open Real Finset
noncomputable section

theorem line_main_total {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ (V : Finset (Fin n → ℤ)),
      (∀ v ∈ V,PrimitiveVector v) → (∀ v ∈ V,‖euclideanIntVector v‖ ≤ lineCutoff n T) →
      ∀ b : Body, ∑ v ∈ V,lineMainError b T v ≤ B*T^(n^2-n+1) := by
  let K := orthogonalMomentCost n
  have hK : 0 ≤ K := by
    simpa [K] using orthogonal_moment_bound hn (R := 1) le_rfl ∅ (by simp)
  have hn' : 2 ≤ n := by omega
  have hm : ∀ (j : ℕ) (V : Finset (Fin n → ℤ)), (∀ v ∈ V,PrimitiveVector v) →
      (∀ v ∈ V,(2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j) →
      ∑ v ∈ V,orthogonalLastMinimum v ≤ K * ((2:ℝ)^j)^n * lineRho n j := by
    intro j V hv hV
    simpa only [lineRho,one_div,K] using
      orthogonal_moment_bound hn (R := (2:ℝ)^j) (one_le_pow₀ (by norm_num)) V
        (fun v h => ⟨hv v h,(hV v h).2.le⟩)
  obtain ⟨B,hB,h⟩ := lineRho_sum hn'
  have hc := restoredLineCost_nonneg n
  have hk := zero_lt_one.trans_le (one_le_shortEigenConstant hn')
  refine ⟨restoredLineCost n*K*B*shortEigenConstant n,by positivity,fun {T} ht V hv hV b => ?_⟩
  let J := lineDyadicIndex (lineCutoff n T)
  have ht' := zero_lt_one.trans_le ht
  have hJ : (2:ℝ)^J ≤ lineCutoff n T := (lineDyadicIndex_bounds (one_le_lineCutoff hn' ht)).1
  have hsum := h (mul_pos hk ht') hJ
  have hh (j : ℕ) : (∑ v ∈ lineShell V j,lineMainError b T v) ≤
      restoredLineCost n*T^(n^2-n)*K * lineRho n j := by
    have hu : ∀ v ∈ lineShell V j, PrimitiveVector v := fun v h => hv v (mem_filter.mp h).1
    have hs := hm j (lineShell V j) hu (fun _ h => lineShell_bounds hv h)
    refine (lineShell_error hn' b ht' (by positivity : 0 < (2:ℝ)^j) (lineShell V j) hu
      (fun _ h => (lineShell_bounds hv h).1)).trans ?_
    apply (div_le_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ restoredLineCost n*T^(n^2-n))).trans_eq ?_
    ring
  rw [lineShell_sum V hV]
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

end
end Matrices

namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section

theorem bad_line_total {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ b : Body, lineBadTotal n b T ≤ B*T^(n^2-n+1) := by
  let K := orthogonalTailCost n
  let a := orthogonalTailExponent n
  have hK : 0 ≤ K := by
    simpa [K] using orthogonal_tail_bound hn (R := 1) (s := 1) le_rfl le_rfl ∅ (by simp)
  have ha : 0 < a := zero_lt_one.trans (orthogonalTailExponent_gt_one hn)
  have hn' : 2 ≤ n := by omega
  have htail : ∀ (j : ℕ) (s : ℝ), 1 ≤ s → ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V,PrimitiveVector v) →
      (∀ v ∈ V,(2:ℝ)^j ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*(2:ℝ)^j) →
      (∀ v ∈ V,s*lineRho n j < orthogonalLastMinimum v) →
      (V.card:ℝ) ≤ K * ((2:ℝ)^j)^n * s^(-a) := by
    intro j s hs V hv hV hlast
    have hu := orthogonal_tail_bound hn (R := (2:ℝ)^j) (one_le_pow₀ (by norm_num)) hs V
      (fun v h => ⟨hv v h,(hV v h).2.le, by simpa [lineRho] using (hlast v h).le⟩)
    simpa only [K,a,orthogonalTailExponent,neg_div] using hu
  let C := shortEigenConstant n
  let D : ℕ := n^2-n+1
  have hc : 0 < C := zero_lt_one.trans_le (one_le_shortEigenConstant hn')
  obtain ⟨c,hc',h⟩ := badLineFamily_shell_split hn' hc.le
  let A := (5:ℝ)^n * lineSieveCost n
  let L := lineMatrixCost n C
  let U := A + L*K + L*5^n
  have hA : 0 ≤ A := mul_nonneg (by positivity) (lineSieveCost_nonneg n)
  have hL : 0 ≤ L := lineMatrixCost_nonneg _ hc.le
  have hU : 0 ≤ U := by unfold U; positivity
  have hH : 1 ≤ lineThreshold n := le_max_left _ _
  obtain ⟨B,hB,hs⟩ := lineScale_sum hn' (pow_pos hc (n-1)) hH hc' (by positivity : 0 < a/2)
  refine ⟨U * n^D * B,by positivity,fun {T} ht b => ?_⟩
  let V := lineCutoffVectors n T
  have hv (v) (h : v ∈ V) := (mem_lineCutoffVectors.mp h).1
  have hV (v) (h : v ∈ V) : ‖euclideanIntVector v‖ ≤ lineCutoff n T :=
    (mem_lineCutoffVectors.mp h).2.2
  have ht' := zero_lt_one.trans_le ht
  have hJ := (lineDyadicIndex_bounds (one_le_lineCutoff hn' ht)).1
  have hsum := hs ht' (hJ.trans_eq (mul_pow C T (n-1)))
  have hh (j : ℕ) :
      (∑ v ∈ lineShell V j,((badLineFamily b T v).card : ℝ)) ≤
        U * ((n:ℝ)*T)^D * shellLoss (lineThreshold n) c (a/2) (lineScale n T j) := by
    let W := lineShell V j
    let R := (2:ℝ)^j
    let ρ := lineRho n j
    let S := lineScale n T j
    let Y := ((n:ℝ)*T)^D
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hR' := zero_lt_one.trans_le hR
    have hρ : 0 < ρ := by unfold ρ lineRho; positivity
    have hS : 0 < S := lineScale_pos n ht' j
    have hY : 0 ≤ Y := by unfold Y; positivity
    have hm (v) (hw : v ∈ W) : PrimitiveVector v := hv v (mem_filter.mp hw).1
    have hf (v) (hw : v ∈ W) : R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R :=
      lineShell_bounds hv hw
    have hg (v) (hw : v ∈ W) : orthogonalLastMinimum v ≤ C*T :=
      (mem_lineCutoffVectors.mp (mem_filter.mp hw).1).2.1
    unfold shellLoss
    split
    · have hcard : (W.card:ℝ) ≤ R^n*(5:ℝ)^n := by
        simpa only [mul_pow,mul_comm (5^n : ℝ)] using
          int_vector_shell_card hR W (fun v hv => (hf v hv).2.le)
      refine (lineFamily_shell_count hn' hc.le ht'.le hR' W hcard hm
        (fun v hv => (hf v hv).1) hg b (fun A => ¬FullLineGalois n A.charpoly)).trans ?_
      change L*Y*5^n ≤ U*Y*1
      rw [mul_one,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hY
    · rename_i hhi
      have hh' : lineThreshold n ≤ log S := le_of_not_gt hhi
      have hs' : 1 ≤ sqrt S := by
        have h1 := (log_nonneg_iff hS).mp (zero_le_one.trans (hH.trans hh'))
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
      let F := W.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)
      have hd := htail j (sqrt S) hs' F (fun v h => hm _ (mem_filter.mp h).1)
        (fun v h => hf _ (mem_filter.mp h).1)
        (fun v h => by rw [mul_comm];exact (mem_filter.mp h).2)
      have hp : sqrt S ^ (-a) = S ^ (-(a/2)) := by
        rw [sqrt_eq_rpow,← rpow_mul hS.le];congr 1;ring
      rw [hp] at hd
      have hu : (F.card:ℝ) / R^n ≤ K * S ^ (-(a/2)) :=
        (div_le_iff₀ (by positivity)).mpr (hd.trans_eq (mul_right_comm _ _ _))
      have he : ρ*S ≤ T := (mul_div_cancel₀ _ hρ.ne').le
      refine (h hS hρ.le hR he hh' W hm (fun v h => ⟨(hf v h).1,(hf v h).2.le⟩) hg b).trans ?_
      rw [mul_add (U*Y)]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show A ≤ U by unfold U; linarith [mul_nonneg hL hK,mul_nonneg hL (by positivity : 0 ≤ (5:ℝ)^n)]) hY) (exp_pos _).le
      · refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hL hY)).trans ?_
        rw [← mul_assoc,mul_right_comm L Y K]
        have hK' : L*K ≤ U := (le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hY)
          (Real.rpow_nonneg hS.le _)
  unfold lineBadTotal
  rw [lineShell_sum V hV]
  refine (sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  change U*((n:ℝ)*T)^D*B = U*n^D*B*T^D
  rw [mul_pow]
  ring

end
end Matrices

namespace Matrices
open Real Finset Filter Asymptotics
noncomputable section

/-- All primitive vectors are counted with both signs, accounting for the factor 1/2. -/
theorem eigenvalueCount_error {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 1 ≤ T →
      |(eigenvalueCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T| ≤
        C * T^(n^2-n+1) := by
  obtain ⟨A,hA,hbad⟩ := bad_line_total hn
  obtain ⟨B,hB,hmain⟩ := line_main_total hn
  have hc := zero_lt_one.trans_le (one_le_shortEigenConstant (show 2 ≤ n by omega))
  obtain ⟨L,hL,hline⟩ := harmonicLines_scaled (show 2 < n by omega) b (pow_pos hc (n-1))
  refine ⟨(A+B)/2+L, by positivity, fun {T} ht => ?_⟩
  let V := primitiveVectors n (lineCutoff n T)
  let D := n^2-n+1
  let H := harmonicLines n b (lineCutoff n T)
  have he : |2 * (eigenvalueCount n b T : ℝ) - T^D * H| ≤ (A+B)*T^D := by
    refine (line_total_error hn b ht V (fun _ => mem_primitiveVectors)).trans ?_
    rw [add_mul]
    exact add_le_add (hbad ht b) (hmain ht V (fun _ h => (mem_primitiveVectors.mp h).1)
      (fun _ h => (mem_primitiveVectors.mp h).2) b)
  have hh : |H / 2 - lineConstant n b * log T| ≤ L := by
    unfold H lineCutoff
    rw [mul_pow]
    apply hline T ht
    rw [← mul_pow]
    exact one_le_lineCutoff (by omega) ht
  have hp : 0 ≤ T^D := pow_nonneg (by linarith) _
  have hu := mul_le_mul_of_nonneg_left hh hp
  rw [show T^D * |H / 2 - lineConstant n b * log T| =
    |T^D * (H / 2 - lineConstant n b * log T)| by rw [abs_mul,abs_of_nonneg hp]] at hu
  apply abs_le.mpr
  rw [abs_le] at he hu
  change -(((A+B)/2+L)*T^D) ≤ (eigenvalueCount n b T : ℝ) - lineConstant n b * T^D * log T ∧
    (eigenvalueCount n b T : ℝ) - lineConstant n b * T^D * log T ≤ ((A+B)/2+L)*T^D
  constructor <;> linarith

/-- The first assertion of Theorem 1 for the box and the Frobenius ball. -/
theorem reducibleCount_asymptotic {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    (fun T => (reducibleCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  obtain ⟨A,hA,he⟩ := eigenvalueCount_error hn b
  obtain ⟨B,hB,hg⟩ := reducible_eigenvalue_gap hn b
  refine Asymptotics.isBigO_iff.mpr ⟨A+B,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have hp : 1 ≤ T := by linarith
  have hu := hg ht
  have hl := eigenvalueCount_le_reducibleCount (show 2 ≤ n by omega) b T
  rw [Nat.cast_sub hl] at hu
  have hz : (eigenvalueCount n b T : ℝ) ≤ reducibleCount n b T := by exact_mod_cast hl
  have hm := abs_le.mp (he hp)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ T) _)]
  have hs : 0 ≤ B * T^(n^2-n+1) := by positivity
  apply abs_le.mpr
  constructor <;> linarith

/-- The same error scale controls all reducible matrices without a linear factor
and an irreducible complementary factor with the full symmetric action. -/
theorem exceptionalLineCount_isBigO {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    (fun T => (exceptionalLineCount n b T : ℝ)) =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  obtain ⟨A,_,hbad⟩ := bad_line_total hn
  obtain ⟨B,_,hg⟩ := reducible_eigenvalue_gap hn b
  refine Asymptotics.isBigO_iff.mpr ⟨B+A,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have hp : 1 ≤ T := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ T) _),add_mul]
  exact (exceptionalLineCount_le hn b hp).trans (add_le_add (hg ht) (hbad hp b))

end
end Matrices
