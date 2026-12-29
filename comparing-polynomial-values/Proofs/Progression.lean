module

public import Proofs.Denominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A residue class of integral values and its specialization. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {P : ℚ[X]} {r b D : ℕ} {F : ℤ[X]}

def line (D r : ℕ) : ℤ[X] := C (D:ℤ)*X+C (r:ℤ)

lemma line_degree (h : 0 < D) : (line D r).natDegree = 1 := by
  rw [line,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C_mul_X _ (by omega),natDegree_C];decide)]
  exact natDegree_C_mul_X _ (by omega)

lemma line_growth (h : 0 < D) : Growth (line D r) := by
  refine ⟨by rw [line_degree h];decide,?_⟩
  rw [line,leadingCoeff_add_of_degree_lt' (degree_lt_degree
    (by rw [natDegree_C_mul_X _ (by omega),natDegree_C];decide)),leadingCoeff_C_mul_X]
  exact_mod_cast h

lemma denom_growth (d : 0 < P.natDegree) (l : 0 < P.leadingCoeff)
    (h : 0 < D) (eq : ratPoly F = C (D:ℚ)*P) :
    Growth F ∧ F.natDegree = P.natDegree := by
  have eg := congrArg Polynomial.natDegree eq
  have el := congrArg Polynomial.leadingCoeff eq
  unfold ratPoly at eg el
  rw [natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
    natDegree_C_mul (by positivity)] at eg
  rw [leadingCoeff_map_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
    leadingCoeff_mul,leadingCoeff_C] at el
  change (F.leadingCoeff:ℚ) = _ at el
  exact ⟨⟨by omega,by exact_mod_cast (show 0 < (F.leadingCoeff:ℚ) by rw [el];positivity)⟩,eg⟩

lemma progression (d : 0 < P.natDegree) (l : 0 < P.leadingCoeff)
    (hr : P.eval (r:ℚ) = b) (h : 0 < D) (eq : ratPoly F = C (D:ℚ)*P) :
    ∃ H : ℤ[X], Growth H ∧ H.natDegree = P.natDegree ∧
      F.comp (line D r) = C (D:ℤ)*H ∧ P.comp (ratPoly (line D r)) = ratPoly H := by
  have ev := rat_eval F r
  rw [eq,eval_mul,eval_C,hr] at ev
  have ez : F.eval (r:ℤ) = D*b := by exact_mod_cast ev.symm
  have dv : X - C (r:ℤ) ∣ F-C (F.eval (r:ℤ)) := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  obtain ⟨T,et⟩ := dv
  have hh : F.comp (line D r) = C (D:ℤ)*(X*T.comp (line D r)+C (b:ℤ)) := by
    have ee := congrArg (fun U : ℤ[X] => U.comp (line D r)) et
    simp only [sub_comp,C_comp,mul_comp,X_comp] at ee
    rw [ez,map_mul,show line D r - C (r:ℤ) = C (D:ℤ)*X from add_sub_cancel_right _ _] at ee
    linear_combination ee
  let H := X*T.comp (line D r)+C (b:ℤ)
  have f := denom_growth d l h eq
  have grow := f.1.comp (line_growth (r:=r) h)
  have gh := congrArg Polynomial.natDegree hh
  rw [natDegree_comp,line_degree h,mul_one,natDegree_C_mul (by omega)] at gh
  have deg : H.natDegree = P.natDegree := gh.symm.trans f.2
  have lead := grow.2
  rw [hh,leadingCoeff_mul,leadingCoeff_C] at lead
  refine ⟨H,⟨by rw [deg];exact d,pos_of_mul_pos_right lead (by omega)⟩,deg,hh,?_⟩
  have em := congrArg ratPoly hh
  unfold ratPoly at em
  rw [map_comp,Polynomial.map_mul,map_C] at em
  change (ratPoly F).comp _ = C (↑(D:ℤ):ℚ)*ratPoly H at em
  rw [eq,C_mul_comp,Int.cast_natCast] at em
  exact mul_left_cancel₀ (C_ne_zero.mpr (by positivity)) em

lemma progresses (h : 0 < D) (r t : ℕ) :
    ∃ j ≤ r+D, ∃ s : ℕ, tower t+j = D*s+r := by
  have hh := Nat.mod_add_div (tower t) D
  refine ⟨r+D-tower t%D,by omega,tower t / D+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mod_lt (tower t) h
  omega

lemma to_integer (h : 0 < D) (eq : ratPoly F = C (D:ℚ)*P)
    (dvd : C (D:ℤ) ∣ F) : ∃ U : ℤ[X], P = ratPoly U := by
  obtain ⟨U,hu⟩ := dvd
  refine ⟨U,?_⟩
  rw [hu,ratPoly,Polynomial.map_mul,map_C] at eq
  change C (↑(D:ℤ):ℚ)*ratPoly U = _ at eq
  rw [Int.cast_natCast] at eq
  exact mul_left_cancel₀ (C_ne_zero.mpr (by positivity)) eq.symm

end PolyPowers
