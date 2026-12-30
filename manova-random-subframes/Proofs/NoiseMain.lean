module

public import Proofs.NoiseDeficit
public import Proofs.OptimalReal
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

variable {δ : ℝ}

theorem finite [Nonempty ι] (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hM : (Fintype.card κ:ℝ)=γ*Fintype.card ι) (hK : (k:ℝ)=Fintype.card ι*p)
    (hN : Fintype.card κ ≤ Fintype.card ι) (hk : k < Fintype.card κ)
    (hb : Benchmark γ p 1 e) (hf : Regular F k) (hu : ∀ i, (Fᴴ*F) i i=1) :
    0 ≤ excess F k ∧ Fintype.card ι * capGap γ p 1 e F ≤
      Fintype.card ι * excess F k + 49/p := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hk0 : (0:ℝ) < k := by rw [hK];positivity
  have hd := excess_pos hf hk.le hN hu (by exact_mod_cast hk0)
  have he := compare hg hp hq hM hK hN hk hb hf (lower_volume hf hk hN)
  have hh : k*e*excess F k ≤ k*excess F k :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk0.le hb.2.1.le) hd
  have ht := uniform_log F hp hq zero_lt_one hK.symm (unit_rt F hu)
  rw [←abs_of_nonneg hn.le,←abs_mul,abs_le] at ht
  have h1 := ht.1
  rw [hK] at hh he
  refine ⟨hd,?_⟩
  rw [capGap]
  field_simp at h1 ⊢
  linarith

theorem stability (hd : 0 < δ) :
    ∃ K : ℝ, 0<K ∧
    ∀ (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (F : Matrix J I ℂ)
      (γ p : ℝ) (k : ℕ), γ ∈ Set.Icc δ (1-δ) → p ∈ Set.Icc δ (1-δ) →
      (Fintype.card J:ℝ) = γ*Fintype.card I → Fintype.card I*p=(k:ℝ) →
      k<Fintype.card J → PosDef (F*Fᴴ) → (∀ i, (Fᴴ*F) i i=1) → Regular F k →
      0 ≤ excess F k ∧ subframeLoss γ F ≤ K*(Fintype.card I*excess F k + 49/p) := by
  obtain ⟨_,K,_,hk,_,hl⟩ := controls hd 1
  refine ⟨2*K,by positivity,?_⟩
  intro I J _ _ _ _ _ _ F γ p k hg hp hM hK hk' hpos hu hf
  have hg0 := hd.trans_le hg.1
  have hg1 := hg.2.trans_lt (sub_lt_self _ hd)
  have hp0 := hd.trans_le hp.1
  have hp1 := hp.2.trans_lt (sub_lt_self _ hd)
  have hN : Fintype.card J ≤ Fintype.card I := by
    exact_mod_cast (show (Fintype.card J:ℝ) ≤ Fintype.card I by
      rw [hM];exact mul_le_of_le_one_left (by positivity) hg1.le)
  obtain ⟨e,hb,_⟩ := benchmark_exists hg0 hp0 hp1 zero_lt_one
  have hs := finite hg0 hp0 hp1 hM hK.symm hN hk' hb hf hu
  have he := lower_cap F hd hg hp ⟨hg.1.trans hg1.le,le_rfl⟩ hk hl hM (unit_rt F hu) hpos hb
  exact ⟨hs.1,he.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity))⟩


end Noise

end ManovaMoments
