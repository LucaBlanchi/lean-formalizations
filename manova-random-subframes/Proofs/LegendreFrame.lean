module

public import Proofs.LegendreInterval
public import Proofs.BinaryExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Legendre
open ZMod
variable {N m d : ℕ} [Fact N.Prime]
local notation "K" => ZMod N
local notation "ψ" => ZMod.stdAddChar

theorem chi_zero : χ (0:K) = 0 := by simp [χ]
theorem dichotomy {a : ZMod N} (h : a ≠ 0) : χ a = 1 ∨ χ a = -1 := by
  unfold χ;exact_mod_cast quadraticChar_dichotomy h
theorem chi_norm (a : K) : ‖χ a‖ ≤ 1 := by
  by_cases h : a=0
  · simp [h,chi_zero]
  rcases dichotomy h with h|h <;> simp [h]

def symbol (x : K) : ℂ := if x=0 then 1 else χ x
theorem symbol_sign (x : K) : symbol x=1 ∨ symbol x= -1 := by
  by_cases h : x=0
  · simp [h,symbol]
  simpa [symbol,h] using dichotomy h

theorem symbol_sq (x : K) : symbol x^2=1 := by
  rcases symbol_sign x with h|h <;> simp [h]

theorem chi_neg (x : K) : χ (-x) = χ (-1:K)*χ x := by rw [←chi_mul,neg_one_mul]

theorem chi_sum (hc : ringChar K ≠ 2) : ∑ x : K, χ x = 0 := by
  unfold χ
  exact_mod_cast quadraticChar_sum_zero hc

theorem shift_sum (hc : ringChar K ≠ 2) (i : K) : ∑ x, χ (i-x) = 0 :=
  (Equiv.sum_comp (Equiv.subLeft i) χ).trans (chi_sum hc)

theorem shift_pair (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (i j : K) :
    ∑ x, χ (i-x)*χ (j-x) = (if i=j then (N:ℂ) else 0)-1 := by
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,←add_sum_erase _ _ (mem_univ i),sub_self,chi_zero,zero_mul,zero_add]
    rw [sum_congr rfl fun x hx => show χ (i-x)*χ (i-x)=1 by
      rw [←sq,chi_sq (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hx).1))]]
    simp [card_erase_of_mem,ZMod.card,Nat.cast_sub (show 1≤N from NeZero.pos N)]
  have he (x : K) : χ (i-x)*χ (j-x)=χ (x-i)*χ (x-j) := by
    rw [←neg_sub x i,←neg_sub x j,chi_neg (x-i),chi_neg (x-j),mul_mul_mul_comm,
      ←sq,chi_sq (neg_ne_zero.mpr one_ne_zero),one_mul]
  simpa only [corr,mul_zero,AddChar.map_zero_eq_one,mul_one,ite_eq_right h,zero_sub,he] using
    corr_zero h2 hc i j (Ne.symm h)

def B (N : ℕ) [Fact N.Prime] : Mat (ZMod N) := of fun i j => χ (i-j)
def J (N : ℕ) [Fact N.Prime] : Mat (ZMod N) := of fun _ _ => 1

theorem double_B (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) :
    B N * B N = χ (-1:K) • ((N:ℂ) • (1:Mat K) - J N) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
    mul_ite,mul_one,mul_zero]
  change ∑ x, χ (i-x)*χ (x-j) = χ (-1:K)*((if i=j then (N:ℂ) else 0)-1)
  rw [←shift_pair h2 hc,mul_sum]
  exact sum_congr rfl fun x _ => by rw [←neg_sub j x,chi_neg,mul_left_comm]

theorem invertible (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) : IsUnit (1+B N) := by
  have he : B N * J N = 0 := by
    ext i j
    simp [Matrix.mul_apply,B,J,shift_sum hc]
  let t := χ (-1:K)
  have hh : 1-t*N ≠ 0 := by
    have hu : (1:ℝ) < N := by exact_mod_cast (Fact.out : N.Prime).one_lt
    intro hh
    have hw := congrArg norm (sub_eq_zero.mp hh)
    have ht : ‖t‖=1 := by rcases dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0)) with h|h <;>
      simp [t,h]
    rw [norm_one,norm_mul,ht,Complex.norm_natCast,one_mul] at hw
    exact hu.ne hw
  have hr : (1+B N)*(1-B N-t • J N) = (1-t*N) • (1:Mat K) := by
    rw [add_mul,Matrix.one_mul,mul_sub,mul_sub,Matrix.mul_one,double_B h2 hc,
      Matrix.mul_smul,he,smul_zero,smul_sub,smul_smul,sub_smul,one_smul]
    unfold t
    abel
  have hs : (1+B N)*((1-t*N)⁻¹ • (1-B N-t • J N))=1 := by
    rw [Matrix.mul_smul,hr,smul_smul,inv_mul_cancel₀ hh,one_smul]
  have hdet := congrArg Matrix.det hs
  rw [det_mul,det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

def embed (N : ℕ) [Fact N.Prime] (i : Fin m) : ZMod N := (i.val:ZMod N)

theorem embed_inj (hm : m ≤ N) : Injective (embed N (m:=m)) := by
  intro i j h
  have hh := congrArg ZMod.val h
  rw [embed,embed,val_cast_of_lt (i.isLt.trans_le hm),val_cast_of_lt (j.isLt.trans_le hm)] at hh
  exact Fin.ext hh

def frame (N m d : ℕ) [Fact N.Prime] : Matrix (Fin m) (ZMod N ⊕ Fin d) ℂ :=
  of fun i => Sum.elim (fun j => (Real.sqrt m:ℂ)⁻¹ * symbol (embed N i - j))
    (fun j => (Real.sqrt m:ℂ)⁻¹ * symbol (embed N i) * symbol (embed N i - embed N j))

theorem sign (N m d : ℕ) [Fact N.Prime] : Binary.BinaryEntries m (frame N m d) := by
  intro i j
  rcases j with j|j
  · rcases symbol_sign (embed N i - j) with h|h <;> simp [frame,h]
  rcases symbol_sign (embed N i) with h|h <;>
    rcases symbol_sign (embed N i - embed N j) with r|r <;> simp [frame,h,r]

theorem unit (hm : 0 < m) (d : ℕ) (j : K ⊕ Fin d) :
    ((frame N m d)ᴴ * frame N m d) j j = 1 := by
  rw [(sign N m d).diag,Fintype.card_fin,div_self (by positivity),Complex.ofReal_one]

theorem main_pos (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : 0 < m) (hm' : m ≤ N) (d : ℕ) :
    PosDef (frame N m d * (frame N m d)ᴴ) := by
  let A := (1+B N).submatrix (embed N (m:=m)) id
  let E := (frame N m d).submatrix id Sum.inr
  have he : frame N m d = Binary.join ((Real.sqrt m:ℂ)⁻¹ • A) E := by
    ext i j
    rcases j with j|j
    · simp [Binary.join,A,frame,symbol,B,one_apply,sub_eq_zero]
      split
      next h => simp [h,chi_zero]
      simp
    rfl
  have hpos : PosDef ((1+B N)*(1+B N)ᴴ) := by
    simpa using PosDef.one.mul_mul_conjTranspose_same
      (Matrix.vecMul_injective_iff_isUnit.mpr (invertible h2 hc))
  have hs : PosDef (A*Aᴴ) := by
    rw [show A=(1+B N).submatrix (embed N) id by rfl,conjTranspose_submatrix,
      ←submatrix_mul _ _ _ id _ bijective_id]
    exact hpos.submatrix (embed_inj hm')
  rw [he,Binary.join_product,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine PosDef.add_posSemidef (hs.smul ?_) (posSemidef_self_mul_conjTranspose E)
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_inv,←Complex.ofReal_mul]
  exact_mod_cast (show (0:ℝ)<(Real.sqrt m)⁻¹*(Real.sqrt m)⁻¹ by positivity)

def u (n : ℕ) := (Real.sqrt n)⁻¹
theorem u_pos {n : ℕ} (hn : 0 < n) : 0 < u n := by unfold u; positivity
theorem u_sq (n : ℕ) : u n ^ 2 = (n:ℝ)⁻¹ := by rw [u,inv_pow,Real.sq_sqrt (by positivity)]
theorem u_small (N : ℕ) [Fact N.Prime] : u N ≤ 1 := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh)

def Z (N m : ℕ) [Fact N.Prime] : Matrix (Fin m) (ZMod N) ℂ :=
  of fun i j => (u N:ℂ)*(χ (embed N i-j)+u N)

def padded (N m d : ℕ) [Fact N.Prime] :=
  Binary.join (Z N m) (0 : Matrix (Fin m) (Fin d) ℂ)

theorem row_identity (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (i j : K) :
    (∑ x, ((u N:ℂ)*(χ (i-x)+u N))*((u N:ℂ)*(χ (j-x)+u N))) =
      if i=j then 1 else 0 := by
  let c := (u N:ℂ)
  have he (x : K) :
      c*(χ (i-x)+c)*(c*(χ (j-x)+c)) =
      c^2*(χ (i-x)*χ (j-x) + c*χ (i-x) + c*χ (j-x) + c^2) := by ring
  unfold c at he
  have hu : (u N:ℂ)^2 = (N:ℂ)⁻¹ := by rw [←Complex.ofReal_pow,u_sq,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos N).ne'
  simp only [he,←mul_sum,sum_add_distrib,shift_pair h2 hc,shift_sum hc,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,hu,mul_inv_cancel₀ hn,mul_zero,add_zero,sub_add_cancel]
  split <;> simp [hn]

theorem ortho (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) :
    Z N m * (Z N m)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply,one_apply]
  simpa only [Z,of_apply,conjTranspose_apply,Complex.star_def,map_mul,map_add,Complex.conj_ofReal,
    chi_real,(embed_inj hm).eq_iff] using row_identity h2 hc (embed N i) (embed N j)

theorem padded_ortho (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m ≤ N) (d : ℕ) :
    padded N m d * (padded N m d)ᴴ = 1 := by
  rw [padded,Binary.join_product,ortho h2 hc hm]; simp

theorem raw_fin (m : ℕ) (i j : K) :
    raw m i j = ∑ x : Fin m, χ (embed N x - i)*χ (embed N x - j) := by
  rw [raw,←Fin.sum_univ_eq_sum_range]
  rfl

theorem raw_diag (hm : m ≤ N) (i : K) : ‖raw m i i - m‖ ≤ 1 := by
  have he (x : Fin m) : χ (embed N x - i)*χ (embed N x - i) =
      1-(if embed N x=i then 1 else 0) := by
    by_cases h : embed N x=i
    · simp [h,chi_zero]
    rw [←sq,chi_sq (sub_ne_zero.mpr h),ite_eq_right h,sub_zero]
  rw [raw_fin]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sub_right_comm _ _ (m:ℂ),sub_self,zero_sub,norm_neg]
  by_cases hh : ∃ x : Fin m, embed N x=i
  · obtain ⟨x,rfl⟩ := hh
    simp [(embed_inj hm).eq_iff]
  push Not at hh
  simp [hh]

end Legendre

end ManovaMoments
