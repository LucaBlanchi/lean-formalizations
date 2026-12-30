module

public import Proofs.LegendreCost
public import Proofs.BinarySpinCost
public import Proofs.BinaryWalshCost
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

open Binary
open scoped Fin.CommRing

theorem symbol_matrix (i j : K) : (1+B N) i j = symbol (i-j) := by
  simp [one_apply,B,symbol,sub_eq_zero]
  split
  next h => simp [h,chi_zero]
  simp

theorem cyclic (N : ℕ) [Fact N.Prime] :
    Circuit (1+B N) ((64*Nat.log 2 N+200)*N) := by
  let k := Nat.log 2 N+2
  obtain ⟨hl,hu⟩ := dyadic N
  have hh : N ≤ 2^k := by unfold k;omega
  let w := Complex.exp (2*Real.pi*Complex.I/(2^k:ℕ))
  have hw : IsPrimitiveRoot w (2^k) := Complex.isPrimitiveRoot_exp _ (by positivity)
  let e := ZMod.finEquiv N
  let f (t : Fin (2^k)) := symbol (-(e (decode N t : Fin N)))
  let D := sectionDFT hh w
  have he : (1+B N).submatrix e e = (circulant f).submatrix (Fin.castLE hh) (Fin.castLE hh) := by
    ext i j
    rw [submatrix_apply,symbol_matrix]
    simp only [submatrix_apply,circulant,of_apply,f,decoded hl hh,Fin.cast_val_eq_self,map_sub,
      neg_sub]
  have hs : (1+B N).submatrix e e = D*diagonal (spectrumC w f)*Dᴴ := by
    rw [he,circulant_diag hw,show D=sectionDFT hh w by rfl,sectionDFT,conjTranspose_submatrix]
    ext i j
    simp only [Matrix.mul_apply,submatrix_apply,id_eq]
  have h1 := section_cost hw hh
  have h2 := (h1.mul (diag_cost (spectrumC w f))).mul h1.adj
  change Circuit (D*diagonal (spectrumC w f)*Dᴴ) _ at h2
  rw [←hs] at h2
  have h3 := h2.relabel e.toEquiv.symm e.toEquiv.symm
  have hr : ((1+B N).submatrix e e).submatrix e.toEquiv.symm e.toEquiv.symm = 1+B N := by
    ext i j;simp
  rw [hr] at h3
  apply h3.mono
  rw [Fintype.card_fin]
  refine le_trans (le_of_eq (show _ = (16*k+18)*2^k by ring)) ?_
  exact (Nat.mul_le_mul_left _ hu).trans_eq (by unfold k;ring)

theorem speed (hN : m ≤ N) (d : ℕ) :
    Circuit (frame N m d) (500*(1+Nat.log 2 (N+d))*(N+d)) := by
  let f : K ⊕ Fin d → K := Sum.elim id (embed N)
  let A := (1+B N).submatrix (embed N (m:=m)) f
  let D (i : Fin m) := symbol (embed N i)
  let L : K ⊕ Fin d → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
  let R : K ⊕ Fin d → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
  have he : frame N m d = (Real.sqrt m:ℂ)⁻¹ •
      (A*diagonal L + (diagonal D*A)*diagonal R) := by
    ext i j
    rcases j with j|j <;>
      simp [frame,Matrix.mul_diagonal,Matrix.diagonal_mul,A,D,L,R,f,←symbol_matrix,mul_assoc]
  have h := (cyclic N).restrict (embed N (m:=m)) f
  rw [he]
  apply (((h.mul (diag_cost L)).add (((diag_cost D).mul h).mul (diag_cost R))).scale _).mono
  simp only [Fintype.card_fin,Fintype.card_sum,ZMod.card]
  have hn : N ≤ N+d := by omega
  have hw : Nat.log 2 N * N ≤ Nat.log 2 (N+d)*(N+d) :=
    Nat.mul_le_mul (Nat.log_mono_right hn) hn
  linarith [Nat.zero_le (Nat.log 2 N * N)]

end Legendre

namespace Legendre
variable {N m d : ℕ} [Fact N.Prime]
local notation "K" => ZMod N

theorem full_bound (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) :
    PosSemidef (((2:ℂ)*(1+N)) • 1 - (1+B N)*(1+B N)ᴴ) := by
  let V : Matrix K Unit ℂ := of fun _ _ => 1
  have he : J N = V*Vᴴ := by ext;simp [Matrix.mul_apply,J,V]
  have hj : PosSemidef (J N) := he ▸ posSemidef_self_mul_conjTranspose V
  have hh : B N * (B N)ᴴ = (N:ℂ) • (1:Mat K) - J N := by
    ext i j
    rw [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      mul_ite,mul_one,mul_zero]
    simpa only [B,J,of_apply,conjTranspose_apply,Complex.star_def,chi_real] using shift_pair h2 hc i j
  have hs := (posSemidef_self_mul_conjTranspose (1-B N)).add (hj.add hj)
  refine Eq.mp (congrArg PosSemidef ?_) hs
  rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,
    add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hh,two_mul,add_smul,add_smul,
    one_smul]
  abel

theorem col_bound (A : Matrix (Fin m) K ℂ) (hd : d≤N) :
    let T := A.submatrix id (embed N (m:=d))
    PosSemidef (A*Aᴴ-T*Tᴴ) := by
  let E := embed N (m:=d)
  let S := univ.image E
  let U : Matrix (Fin m) K ℂ := of fun i j => if j∈S then 0 else A i j
  let T := A.submatrix id E
  have hu : A*Aᴴ = U*Uᴴ + T*Tᴴ := by
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply]
    have hs : ∑ l : Fin d, T i l * Tᴴ l j = ∑ l ∈ S, A i l * Aᴴ l j := by
      rw [sum_image (embed_inj hd).injOn];rfl
    rw [hs,←sum_sdiff (subset_univ S) (f:=fun l => A i l * Aᴴ l j)]
    congr 1
    rw [show univ \ S = univ.filter (fun j => j∉S) by ext;simp,sum_filter]
    exact sum_congr rfl fun l _ => by by_cases h : l∈S <;> simp [U,h]
  change PosSemidef (A*Aᴴ - T*Tᴴ)
  rw [hu,add_sub_cancel_right]
  exact posSemidef_self_mul_conjTranspose U

theorem operator (h2 : (2:K)≠0) (hc : ringChar K ≠ 2) (hm : m≤N) (hd : d≤N) :
    PosSemidef (((4:ℂ)*(1+N)/m) • 1 - frame N m d * (frame N m d)ᴴ) := by
  let A := (1+B N).submatrix (embed N (m:=m)) id
  let T := A.submatrix id (embed N (m:=d))
  let D := diagonal (fun i : Fin m => symbol (embed N i))
  let c : ℂ := 2*(1+N)
  have he : frame N m d = (Real.sqrt m:ℂ)⁻¹ • Binary.join A (D*T) := by
    ext i j
    rcases j with j|j
    · change _ = _ * (1+B N) (embed N i) j
      rw [symbol_matrix];rfl
    change _ = (Real.sqrt m:ℂ)⁻¹ * (D*T) i j
    rw [show D=diagonal _ from rfl,Matrix.diagonal_mul,show T i j=(1+B N) (embed N i) (embed N j) from rfl,
      symbol_matrix,←mul_assoc]
    rfl
  have hs : PosSemidef (c • 1 - A*Aᴴ) := by
    have hu := (full_bound h2 hc).submatrix (embed N (m:=m))
    change PosSemidef (c • ((1:Mat K).submatrix (embed N (m:=m)) (embed N)) - ((1+B N)*(1+B N)ᴴ).submatrix (embed N) (embed N)) at hu
    rw [submatrix_one _ (embed_inj hm)] at hu
    unfold A
    rw [conjTranspose_submatrix,←submatrix_mul _ _ _ id _ bijective_id]
    exact hu
  have hD : D*Dᴴ=1 := by
    simp only [D,diagonal_conjTranspose,diagonal_mul_diagonal]
    have ha (x : K) : symbol x * star (symbol x) = 1 := by
      rcases symbol_sign x with h|h <;> simp [h]
    rw [←diagonal_one];congr 1;funext i;exact ha _
  have ht : PosSemidef (c • 1 - T*Tᴴ) := by
    have hu := hs.add (col_bound A hd)
    rwa [sub_add_sub_cancel] at hu
  have hb := ht.mul_mul_conjTranspose_same D
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_mul,Matrix.smul_mul,hD,←Matrix.mul_assoc D T,
    Matrix.mul_assoc (D*T),←conjTranspose_mul] at hb
  have hu := (hs.add hb).smul (by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv]; exact_mod_cast (show (0:ℝ)≤(m:ℝ)⁻¹ by positivity) : (0:ℂ) ≤ (m:ℂ)⁻¹)
  rw [sub_add_sub_comm,←add_smul,smul_sub,smul_smul] at hu
  rw [he,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    map_inv₀,Complex.conj_ofReal,←sq,inv_pow,←Complex.ofReal_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast,Binary.join_product]
  rwa [show (4:ℂ)*(1+N)/m=(m:ℂ)⁻¹*(c+c) by unfold c;ring]

end Legendre

end ManovaMoments
