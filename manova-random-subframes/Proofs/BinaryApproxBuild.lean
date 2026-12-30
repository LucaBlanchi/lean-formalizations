module

public import Proofs.BinaryApprox
public import Proofs.BinaryLiftCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


theorem prepare {δ : ℝ} (hn : 0 < n) (hg : (m:ℝ)/n ∈ Set.Icc δ (1-δ))
    (hδ : 16*Real.sqrt n ≤ δ*n) : 1024 ≤ n ∧
    ∀ N : ℕ, N ≤ n → (n:ℝ)-N ≤ 16*Real.sqrt n → m ≤ N ∧ n-N ≤ N := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := (div_le_iff₀ hn').mp hg.2
  have h2 := (le_div_iff₀ hn').mp hg.1
  constructor
  · have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have h3 : 32 ≤ Real.sqrt n := by
      apply le_of_mul_le_mul_right _ hs
      rw [←pow_two,Real.sq_sqrt hn'.le];linarith
    have hh : (1024:ℝ) ≤ n := by nlinarith [Real.sq_sqrt hn'.le]
    exact_mod_cast hh
  intro N _ hN
  have h3 : (m:ℝ) ≤ N := by linarith
  have h4 : (n:ℝ) ≤ N+N := by linarith
  exact ⟨by exact_mod_cast h3,Nat.sub_le_iff_le_add.mpr (by exact_mod_cast h4)⟩

theorem construct {δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hg : (m:ℝ)/n ∈ Set.Icc δ (1-δ))
    (hδ : 16*Real.sqrt n ≤ δ*n) :
    ∃ F Z : Matrix (Fin m) (Fin n) ℂ, Circuit F (412*(1+Nat.log 2 n)*n) ∧
      Approx F Z ((m:ℝ)/n) (1525+16*Real.sqrt n) ∧
      PosSemidef (((2:ℂ)*n/m) • 1 - F*Fᴴ) ∧
      ∃ i j : Fin n, i≠j ∧ ∀ l, F l i = F l j := by
  obtain ⟨h0,h1⟩ := prepare hn hg hδ
  obtain ⟨I,hI,dI,hN0,hgap0,A,hA⟩ := orders (n-1) (by omega)
  have hN : Fintype.card I ≤ n := by omega
  have hgap : (n:ℝ)-Fintype.card I ≤ 16*Real.sqrt n := by
    have hh := Real.sqrt_le_sqrt (show ((n-1:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le n 1)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hgap0 hh;linarith
  let N := Fintype.card I
  let d := n-N
  let r := N-d
  obtain ⟨hmN,hdN⟩ := h1 _ hN hgap
  have hr : d+r=N := Nat.add_sub_of_le hdN
  have he : d+r+d=n := by unfold d r N at *;omega
  have hN' : m ≤ d+r := by rwa [hr]
  let e : (Fin d ⊕ Fin r) ≃ I := Fintype.equivOfCardEq (by simpa using hr)
  let : Nonempty (Fin d ⊕ Fin r) := Fintype.card_pos_iff.mp
    (by simpa using hm.trans_le hN')
  obtain ⟨Z,hz,hs,hb,hspeed⟩ := rows (hA.reindex A e) m (by simpa using hN')
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hs
  let f : Fin n ≃ (Fin d ⊕ Fin r) ⊕ Fin d := Fintype.equivOfCardEq (by simpa using he.symm)
  obtain ⟨hap,hpos⟩ := approx_block Z hz hs hb hm hN' he f
  let F := (lifted Z).submatrix id f
  let B := (padded Z).submatrix id f
  have hN₁ : Fintype.card (Fin d ⊕ Fin r) ≤ n := by rwa [Fintype.card_congr e]
  refine ⟨F,B,lifted_cost Z hspeed f (hmN.trans hN) hN₁,⟨hap.sign,hap.ortho,hap.cost.trans ?_,hap.factor⟩,?_,?_⟩
  · have hh : (d:ℝ) = n - Fintype.card I := Nat.cast_sub hN
    rw [hh];gcongr
  swap
  · let i : Fin d := ⟨0,by unfold d N; omega⟩
    refine ⟨f.symm (.inl (.inl i)),f.symm (.inr i),by simp,?_⟩
    intro l
    unfold F
    rw [submatrix_apply,submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  have hx : (d:ℂ) + r + d = n := by exact_mod_cast he
  have hh : (2:ℂ)*n/m = 2*d/m + 2*(d+r)/m := by rw [←hx];ring
  rw [hh,add_smul,add_sub_assoc]
  exact (PosSemidef.one.smul (by
    rw [show 2*(d:ℂ)/m=((2*d/m:ℝ):ℂ) by push_cast;rfl];exact_mod_cast (show (0:ℝ) ≤ 2*d/m by positivity) : (0:ℂ) ≤ 2*d/m)).add hpos


end Binary

end ManovaMoments
