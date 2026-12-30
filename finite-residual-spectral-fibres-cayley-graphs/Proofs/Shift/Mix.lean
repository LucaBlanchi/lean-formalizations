module
public import Proofs.Shift.Fresh

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

abbrev e₁ : Plane := (1,0)
abbrev e₂ : Plane := (0,1)

lemma expand (v : Plane) : v.1 • e₁ + v.2 • e₂ = v := by
  ext <;> simp [e₁,e₂]

lemma determined (A B : Plane →+ Plane) (h : A e₁ = B e₁) (k : A e₂ = B e₂) : A = B := by
  ext v : 1
  conv => lhs;rw [← expand v,map_add,map_zsmul,map_zsmul,h,k,← map_zsmul,← map_zsmul,← map_add,expand]

instance : Countable Span := by
  apply Injective.countable (f:=fun s : Span => (s.k,s.A e₁,s.A e₂,s.B e₁,s.B e₂))
  rintro ⟨k,h,A,B,a,b⟩ ⟨l,g,C,D,c,d⟩ he
  simp only [Prod.mk.injEq] at he
  have ha := determined A C he.2.1 he.2.2.1
  have hb := determined B D he.2.2.2.1 he.2.2.2.2
  obtain rfl := he.1
  subst C D; rfl

def ident : Span := ⟨1,by decide,AddMonoidHom.id _,AddMonoidHom.id _,by simp,by simp⟩

namespace Span
variable (C : Span)

def norm (s : Bool) (v : Plane) := if s then C.k • v else C.A v
def arg (x : Plane) (s : Bool) (v : Plane) := if s then C.A x + v else C.k • x + v

lemma connect (x v : Plane) (s : Bool) (p : ℕ) (h : p.Coprime C.k) :
    p ∣ gcd (C.arg (C.B x) s v) ↔ p ∣ gcd ((C.k*(C.k*C.k)) • x + C.norm s v) := by
  cases s
  · simp only [arg,norm,Bool.false_eq_true,↓reduceIte]
    rw [← C.detect h,map_add,map_nsmul,C.ab,← mul_smul]
  · simp only [arg,norm,↓reduceIte,C.ab]
    rw [mul_smul C.k (C.k*C.k),← smul_add]
    exact ⟨fun h' => dvd_trans h' ((dvd_gcd _ _).mpr (by
      obtain ⟨z,hz⟩ := (dvd_gcd _ _).mp (dvd_refl (gcd ((C.k*C.k) • x+v)))
      exact ⟨C.k • z,by rw [smul_comm (gcd _) C.k,← hz]⟩)),coprime_remove h _⟩

abbrev Test := Bool × Plane
def Valid (E : Finset Test) (z : Plane) (u : Bits) : Prop :=
  ∃ x : Plane, ∀ e ∈ E, 4 < gcd (C.arg x e.1 e.2) ∧
    (u (gcd (C.arg x e.1 e.2)) = true ↔ C.norm e.1 e.2 = z)

lemma assign (E : Finset Test) (b : ℕ) :
    ∃ x : Plane, (∀ e ∈ E, b < gcd (C.arg x e.1 e.2)) ∧
      (∀ e ∈ E, ∀ d ∈ E, gcd (C.arg x e.1 e.2) = gcd (C.arg x d.1 d.2) →
        C.norm e.1 e.2 = C.norm d.1 d.2) := by
  let S := insert (0:Plane) (insert e₁ (E.image fun e => C.norm e.1 e.2))
  obtain ⟨t,h⟩ := fresh S (C.k*(C.k*C.k)) (Nat.mul_pos C.pos (Nat.mul_pos C.pos C.pos)) b
  have mem (e : Test) (he : e ∈ E) : C.norm e.1 e.2 ∈ S := by
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ he))
  refine ⟨C.B t,fun e he => ?_,fun e he d hd hed => ?_⟩
  · have nz : 0 < gcd (C.arg (C.B t) e.1 e.2) := by
      by_contra! hz
      have hh (v : Plane) (hv : v ∈ S) : v = C.norm e.1 e.2 := by
        obtain ⟨p,_,hc,_,hu⟩ := h v hv
        exact hu _ (mem e he) ((C.connect t _ _ p (Nat.coprime_mul_iff_right.mp hc).1).mp
          (by rw [Nat.eq_zero_of_le_zero hz];simp))
      have heq : (0 : Plane) = e₁ := (hh 0 (by simp [S])).trans (hh e₁ (by simp [S])).symm
      exact (by decide : (0 : Plane) ≠ e₁) heq
    obtain ⟨p,hb,hc,hd,_⟩ := h _ (mem e he)
    exact hb.trans_le (Nat.le_of_dvd nz ((C.connect t _ _ p (Nat.coprime_mul_iff_right.mp hc).1).mpr hd))
  · obtain ⟨p,_,hc,hm,hu⟩ := h _ (mem e he)
    have h' := (Nat.coprime_mul_iff_right.mp hc).1
    have hg := (C.connect t _ _ p h').mpr hm
    rw [hed] at hg
    exact hu _ (mem d hd) ((C.connect t _ _ p h').mp hg)
end Span

end FiniteResidual.Shift
