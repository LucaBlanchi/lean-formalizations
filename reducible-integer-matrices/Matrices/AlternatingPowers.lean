module

public import Matrices.AlternatingShellData

@[expose] public section

namespace Matrices
open Finset

def altDefectFour (t : ℕ) (m : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![m 1-m 0,m 2-m 1,m 3-m 2,2*t-(m 0+m 1+m 2+m 3)]

def altDefectTwo (t : ℕ) (m : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![m 1-m 0,t-(m 0+m 1)]

theorem altAdmissible_four {t : ℕ} {m : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) : m 0 ≤ m 1 ∧ m 1 ≤ m 2 ∧ m 2 ≤ m 3 ∧
      m 0+m 3 ≤ t ∧ m 1+m 2 ≤ t :=
  ⟨hm (by decide),hm (by decide),hm (by decide),ha 0,ha 1⟩

theorem altDefectFour_inj {t : ℕ} {m p : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) (hp : Monotone p) (hb : AltAdmissible t p)
    (he : altDefectFour t m = altDefectFour t p) : m = p := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := altAdmissible_four hm ha
  obtain ⟨k0,k1,k2,k3,k4⟩ := altAdmissible_four hp hb
  have he0 : m 1-m 0 = p 1-p 0 := congrFun he 0
  have he1 : m 2-m 1 = p 2-p 1 := congrFun he 1
  have he2 : m 3-m 2 = p 3-p 2 := congrFun he 2
  have he3 : 2*t-(m 0+m 1+m 2+m 3) = 2*t-(p 0+p 1+p 2+p 3) := congrFun he 3
  funext i
  fin_cases i <;> norm_num <;> omega

theorem altDefectTwo_inj {t : ℕ} {m p : Fin 2 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) (hp : Monotone p) (hb : AltAdmissible t p)
    (he : altDefectTwo t m = altDefectTwo t p) : m = p := by
  have h0 : m 0 ≤ m 1 := hm (by decide)
  have k0 : p 0 ≤ p 1 := hp (by decide)
  have h1 : m 0+m 1 ≤ t := ha 0
  have k1 : p 0+p 1 ≤ t := hb 0
  have he0 : m 1-m 0 = p 1-p 0 := congrFun he 0
  have he1 : t-(m 0+m 1) = t-(p 0+p 1) := congrFun he 1
  funext i
  fin_cases i <;> norm_num <;> omega

theorem altDefectTwo_le {t : ℕ} {m : Fin 2 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) :
    6 * (∑ i, m i) + altCoeffPower t m + (∑ i, altDefectTwo t m i) ≤
      6*t + altShearPower m := by
  have h0 : m 0 ≤ m 1 := hm (by decide)
  have h1 : m 0+m 1 ≤ t := ha 0
  norm_num [Fin.sum_univ_two,altCoeffPower,altCoeffDegree,altShearPower,altDefectTwo]
  omega

set_option maxHeartbeats 1500000 in
theorem altDefectFour_le {t : ℕ} {m : Fin 4 → ℕ} (hm : Monotone m)
    (ha : AltAdmissible t m) :
    6 * (∑ i, m i) + altCoeffPower t m + (∑ i, altDefectFour t m i) ≤
      12*t + altShearPower m := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := altAdmissible_four hm ha
  norm_num [Fin.sum_univ_four,altCoeffPower,altCoeffDegree,altShearPower,altDefectFour]
  omega

end Matrices
