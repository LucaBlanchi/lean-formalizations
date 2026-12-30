module

public import Proofs.NoiseChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

def w (e : ℝ) (k j : ℕ) := e^j * (1-e)^(k-j)

def score (e : ℝ) (k : ℕ) (f : Finset ι → ℝ) (S : Finset ι) :=
  ∑ j ∈ range (k+1), w e k j * inside f j S

theorem bin_score (e : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    E e (fun b : Bits (Fin k) => f (support b).card) =
      ∑ j ∈ range (k+1), w e k j * ((k.choose j:ℝ)*f j) := by
  rw [bern_sum e (fun S : Finset (Fin k) => f S.card)]
  have he (S : Finset (Fin k)) (_ : S∈univ) : S.card∈range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))
  rw [←sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun j _ => ?_
  have hL : univ.filter (fun S : Finset (Fin k) => S.card = j) = layer (Fin k) j := by
    ext S;simp [mem_layer]
  rw [hL]
  have hh (S : Finset (Fin k)) (hs : S∈layer (Fin k) j) :
      e^S.card * (1-e)^(Fintype.card (Fin k)-S.card) * f S.card = w e k j * f j := by
    rw [(mem_layer _).mp hs,Fintype.card_fin];rfl
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,layer,card_powersetCard,card_univ,
    Fintype.card_fin];ring

theorem score_mean (e : ℝ) (hk : k ≤ Fintype.card ι) (f : Finset ι → ℝ) :
    ave (score e k f) k = E e (fun b : Bits (Fin k) => ave f (support b).card) := by
  unfold score
  rw [ave_sum (range (k+1)) (fun j S => w e k j * inside f j S),bin_score e k (ave f)]
  refine sum_congr rfl fun j hj => ?_
  rw [ave_mul,inside_mean f (Nat.le_of_lt_succ (mem_range.mp hj)) hk]

omit [DecidableEq ι] [Fintype ι] in
theorem score_const (e : ℝ) (hs : S.card=k) :
    score e k (fun _ => 1) S = 1 := by
  have he := bin_score e k (fun _ => 1)
  rw [E_const] at he
  simpa [score,inside,card_powersetCard,hs] using he.symm

omit [DecidableEq ι] [Fintype ι] in
theorem score_mono (he : 0 < e) (hf : e < 1) {f g : Finset ι → ℝ}
    (h : ∀ T ⊆ S, f T ≤ g T) :
    score e k f S ≤ score e k g S := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun T ht => h T (mem_powersetCard.mp ht).1) ?_
  have := sub_pos.mpr hf
  unfold w; positivity

theorem variance (k) (hp : Density p) :
    E p (fun b : Bits (Fin k) => (pop b-k*p)^2) ≤ k*p*(1-p) := by
  let f (b : Bits (Fin k)) := pop b-k*p
  have hm : E p f = 0 := by unfold f;rw [E_sub,E_pop,E_const,Fintype.card_fin,sub_self]
  have hc : mean p (fun b => (f b:ℂ)) = 0 := by
    simpa only [mean,E,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using
      congrArg Complex.ofReal hm
  have hj (i : Fin k) (b : Bits (Fin k)) : jump i (fun b => (f b:ℂ)) b = 1 := by
    rw [jump,←Complex.ofReal_sub]
    unfold f;rw [sub_sub_sub_cancel_right,jump_pop,Complex.ofReal_one]
  have he := efron_stein hp (fun b => (f b:ℂ))
  rw [hc] at he
  simp only [hj,norm_one,one_pow,E_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at he
  exact he.trans_eq (by ring)


end Noise

end ManovaMoments
