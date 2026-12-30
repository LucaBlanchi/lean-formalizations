module

public import Proofs.JetEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact support restricts the accumulated errors to O(L) active ticks. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {W : Type} [Fintype W] {S : Stage W} {f d a : ℝ} {L T t : ℕ}

def time (L : ℕ) (a : ℝ) (t : ℕ) := ((t:ℝ)-a)*(L:ℝ)⁻¹
def packet (L : ℕ) (a : ℝ) : Signal := fun t => wave 0 (time L a t)
def active (L : ℕ) (a : ℝ) := Ico ⌊a⌋₊ (⌊a⌋₊+8*L)

theorem time_succ (L t : ℕ) (a : ℝ) :
    time L a (t+1) = time L a t + (L:ℝ)⁻¹ := by unfold time;push_cast;ring

theorem time_add (L t : ℕ) (a d : ℝ) :
    time L (a+d) t = time L a t - d*(L:ℝ)⁻¹ := by unfold time;ring

theorem outside (hL : 0 < L) (ha : 0 ≤ a) (ht : t ∉ active L a) (hd : 0 ≤ d) (hd' : d ≤ L) :
    (time L a t < 1 ∨ 5 < time L a t) ∧
    (time L a (t+1) < 1 ∨ 5 < time L a (t+1)) ∧
    (time L (a+d) t < 1 ∨ 5 < time L (a+d) t) := by
  have hp : (0:ℝ)<L := by positivity
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  simp only [active,mem_Ico,not_and_or,not_le,not_lt] at ht
  simp only [time,← div_eq_mul_inv,div_lt_iff₀ hp,lt_div_iff₀ hp,Nat.cast_add,Nat.cast_one]
  rcases ht with h|h
  · have hh := lt_of_lt_of_le (Nat.cast_lt.mpr h) (Nat.floor_le ha)
    exact ⟨Or.inl (by linarith),Or.inl (by linarith),Or.inl (by linarith)⟩
  have hh : (⌊a⌋₊:ℝ) + 8*L ≤ t := by exact_mod_cast h
  have he := Nat.lt_floor_add_one a
  exact ⟨Or.inr (by linarith),Or.inr (by linarith),Or.inr (by linarith)⟩

theorem active_sum {b : Signal} {K : ℝ} (hK : 0 ≤ K) (hb : ∀ i,b i ≤ K)
    (hz : ∀ i,i ∉ active L a → b i = 0) :
    ∑ i ∈ range T,b i ≤ 8*L*K := by
  let s := range T ∩ active L a
  have e : ∑ i ∈ s,b i = ∑ i ∈ range T,b i :=
    sum_subset inter_subset_left fun i h hi => hz i (fun hh => hi (mem_inter.mpr ⟨h,hh⟩))
  rw [←e]
  refine (sum_le_sum (s:=s) (fun i _ => hb i)).trans ?_
  have hc : s.card ≤ 8*L := by
    refine (card_le_card (inter_subset_right (s₁:=range T) (s₂:=active L a))).trans ?_
    simp [active]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hK

theorem packet_lower (hL : 0 < L) (hT : 3*L ≤ T) :
    (L:ℝ) ≤ power T (packet L 0) := by
  have e : (Ico (2*L) (3*L)) ⊆ range T := by intro i; simp;omega
  have he (t : ℕ) (ht : t ∈ Ico (2*L) (3*L)) : (packet L 0 t)^2 = 1 := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    have hh : (t:ℝ) < 3*L := by exact_mod_cast hi
    have hl : (2:ℝ)*L ≤ t := by exact_mod_cast lo
    have hp : (0:ℝ) < L := by positivity
    have hw : packet L 0 t = 1 := by
      unfold packet time
      simp only [sub_zero,← div_eq_mul_inv]
      exact wave_one ((le_div_iff₀ hp).mpr hl) ((div_le_iff₀ hp).mpr (by linarith))
    rw [hw,one_pow]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i => (packet L 0 i)^2) e
    (fun _ _ _ => sq_nonneg _))
  rw [sum_congr rfl he]
  simp [show 3*L-2*L=L by omega]

theorem Jet.traj_out (J : Jet S f d) {x h : ℝ} (hx : x < 1 ∨ 5 < x) :
    J.trajectory x h = 0 := by
  simp [trajectory,combine,coeff,wave_out _ hx]

theorem Jet.traj_start (J : Jet S f d) (ha : 0 ≤ a) (L : ℕ) :
    J.trajectory (time L a 0) (L:ℝ)⁻¹ = 0 := by
  apply J.traj_out
  left
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by simpa) (by positivity)) one_pos

end DirectProduct.Clock
