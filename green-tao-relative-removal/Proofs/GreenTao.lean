module
public import Proofs.PrimeProgression
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}


theorem prime_theorem {B : Set ℕ} (h : ∀ n ∈ B, Nat.Prime n)
    (b : 0 < limsup (fun y : ℕ => ((B ∩ Set.Icc 1 y).ncard:ℝ) / y.primeCounting) atTop)
    (k : ℕ) :
    ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  classical
  have t (y) : (B ∩ Set.Icc 1 y).ncard = count B y := by
    unfold count
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x; simp only [Set.mem_inter_iff,Set.mem_Icc,mem_coe,mem_filter,mem_Icc]; tauto
  simp only [t] at b
  exact primes h b k

theorem finite_szemeredi {δ : ℝ} (p : 0 < δ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → δ*n ≤ B.card →
      ∃ a s : ℕ, 0 < s ∧ ∀ i < k, a+i*s ∈ B := by
  let j := k+2
  have q : 0 < δ/3 := by positivity
  obtain ⟨γ,hγ,wit⟩ := AP.majorant_removal (Fin j) (by positivity : 0 ≤ 1/(δ/3/2))
  have g : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, g.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < (δ/3/4)^Fintype.card (Fin j) * γ))]
    with n hn hd B hB hb
  let N := 2*n+1
  let : NeZero N := ⟨by unfold N; positivity⟩
  let f (x : ZMod N) := if x.val ∈ B then (1:ℝ) else 0
  have b (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f; split <;> norm_num
  have av : δ/3 ≤ 𝔼 x, f x := by
    have e : B.card ≤ (univ.filter fun x : ZMod N => x.val ∈ B).card := by
      have l (y) (u : y ∈ B) : y < N := by have := (mem_Icc.mp (hB u)).2; unfold N; omega
      refine card_le_card_of_injOn (fun y : ℕ => (y:ZMod N)) (fun y u => ?_) ?_
      · exact mem_filter.mpr ⟨mem_univ _,by rwa [ZMod.val_natCast_of_lt (l y u)]⟩
      intro i hi y hy r
      exact (ZMod.val_natCast_of_lt (l i hi)).symm.trans ((congrArg ZMod.val r).trans
        (ZMod.val_natCast_of_lt (l y hy)))
    rw [Fintype.expect_eq_sum_div_card,ZMod.card]
    simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
    refine le_trans ?_ (hb.trans (Nat.cast_le.mpr e))
    have v : (N:ℝ) ≤ 3*n := by exact_mod_cast (show N ≤ 3*n by unfold N; omega)
    nlinarith
  let i : Fin j := ⟨0,by unfold j; omega⟩
  let r : Fin j := ⟨1,by unfold j; omega⟩
  have hc : coeffs N j r = coeffs N j i + 1 := by simp [coeffs,i,r]
  have z : Stone.Near (J:=Fin j) (Y:=ZMod N) (fun _ _ => 1) γ := by
    refine ⟨fun _ _ => zero_le_one,fun _ _ _ => rfl,fun _ _ => ?_⟩
    simpa [Box.val,many,copies] using hγ
  have l : (𝔼 x, f x ^ Fintype.card (Fin j) / Fintype.card (ZMod N)) ≤ 1/(n:ℝ) := by
    rw [ZMod.card,← expect_const (univ_nonempty (α:=ZMod N)) (1/(n:ℝ))]
    apply expect_le_expect
    intro x _
    exact div_le_div₀ zero_le_one (pow_le_one₀ (b x).1 (b x).2)
      (by positivity) (by exact_mod_cast (show n ≤ N by unfold N; omega))
  obtain ⟨a,s,hs,kp⟩ := AP.progressions hc (f:=f) (ν:=fun _ => 1) (fun x => (b x).1)
    (fun x => (b x).2) q av (by simp) (wit _ _ _ z) (l.trans_lt hd)
  have e (i : Fin j) : (a + coeffs N j i*s).val ∈ B := by
    have u := kp i
    by_contra x
    simp [f,x] at u
  have w (i : Fin j) : 2*(a + coeffs N j i*s).val < N ∧
      1*(a + coeffs N j i*s).val+0 ∈ (B:Set ℕ) := by
    have := (mem_Icc.mp (hB (e i))).2
    exact ⟨by unfold N at *; omega,by simpa using e i⟩
  obtain ⟨x,y,t,v⟩ := lift_zmod hs Nat.one_pos w
  exact ⟨x,y,t,fun m hm => v m (by unfold j; omega)⟩
end SimplexRemoval.Sieve
