module
public import Proofs.Shift.Scan

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def gcd (v : Plane) := v.1.gcd v.2

lemma dvd_gcd (p : ℕ) (v : Plane) : p ∣ gcd v ↔ ∃ z : Plane, v = p • z := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_left v.1 v.2)
    obtain ⟨y,hy⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_right v.1 v.2)
    exact ⟨(x,y),Prod.ext (by simpa [nsmul_eq_mul] using hx) (by simpa [nsmul_eq_mul] using hy)⟩
  rintro ⟨⟨x,y⟩,rfl⟩
  apply Int.dvd_gcd <;> simp

lemma gcd_zero (v : Plane) : gcd v = 0 ↔ v = 0 := by
  rw [← zero_dvd_iff,dvd_gcd]; simp

lemma gcd_map (A : Plane →+ Plane) (v : Plane) : gcd v ∣ gcd (A v) := by
  obtain ⟨y,hy⟩ := (dvd_gcd (gcd v) v).mp dvd_rfl
  exact (dvd_gcd _ _).mpr ⟨A y,by conv => lhs;rw [hy,map_nsmul]⟩

lemma gcd_auto (A : Plane ≃+ Plane) (v : Plane) : gcd (A v) = gcd v :=
  Nat.dvd_antisymm (by simpa using gcd_map A.symm.toAddMonoidHom (A v)) (gcd_map A.toAddMonoidHom v)

lemma gcd_diff {p : ℕ} {u v : Plane} (hu : p ∣ gcd u) (hv : p ∣ gcd v) : p ∣ gcd (u-v) := by
  obtain ⟨a,rfl⟩ := (dvd_gcd _ _).mp hu
  obtain ⟨b,rfl⟩ := (dvd_gcd _ _).mp hv
  exact (dvd_gcd _ _).mpr ⟨a-b,(smul_sub ..).symm⟩

lemma gcd_lift {p : ℕ} (u v : Plane) (hu : p ∣ gcd u) : p ∣ gcd (u+p • v) := by
  obtain ⟨a,rfl⟩ := (dvd_gcd _ _).mp hu
  exact (dvd_gcd _ _).mpr ⟨a+v,(smul_add ..).symm⟩

lemma coprime_remove {k p : ℕ} (hp : p.Coprime k) (v : Plane) (h : p ∣ gcd (k • v)) :
    p ∣ gcd v := by
  obtain ⟨u,hu⟩ := (dvd_gcd _ _).mp h
  have ha := Nat.gcd_eq_gcd_ab p k
  rw [hp, Nat.cast_one] at ha
  apply (dvd_gcd _ _).mpr
  refine ⟨p.gcdA k • v + p.gcdB k • u,?_⟩
  calc
    v = (1:ℤ) • v := (one_smul _ v).symm
    _ = _ := by
      conv => lhs;rw [ha,add_smul,mul_comm (k:ℤ),mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul,hu,smul_comm (p.gcdB k)]
      rw [smul_add]

structure Span where
  k : ℕ
  pos : 0 < k
  A : Plane →+ Plane
  B : Plane →+ Plane
  ab : ∀ t, A (B t) = (k*k) • t
  ba : ∀ t, B (A t) = (k*k) • t

def Span.flip (C : Span) : Span := ⟨C.k,C.pos,C.B,C.A,C.ba,C.ab⟩

lemma Span.detect (C : Span) {p : ℕ} (h : p.Coprime C.k) (v : Plane) :
    p ∣ gcd (C.A v) ↔ p ∣ gcd v := by
  refine ⟨fun h' => ?_,fun hv => dvd_trans hv (gcd_map C.A v)⟩
  have he := dvd_trans h' (gcd_map C.B (C.A v))
  rw [C.ba] at he
  exact coprime_remove (h.mul_right h) _ he

end FiniteResidual.Shift
