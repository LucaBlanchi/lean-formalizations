module

public import Proofs.Single.Levels

public import Proofs.MatrixOpen

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]

def rises (p s : ℕ) [Fact p.Prime] := free ((p:ℤ_[p])^s)

def point (p s : ℕ) (b : Bool) : Layer p s :=
  if b then ⟨1,0,0⟩ else ⟨0,1,0⟩

def pi0 (p s : ℕ) := FreeGroup.lift (point p s)

def code (s : ℕ) (g : Two ℤ_[p]) (q : Layer p s) : Prop :=
  let m := (p:ℤ_[p])^s
  ∃ x y z t : ℤ_[p],
    g.val 0 0 = 1+m^2*z ∧ g.val 0 1 = m*x ∧ g.val 1 0 = m*y ∧ g.val 1 1 = 1+m^2*t ∧
    q = ⟨PadicInt.toZModPow s x,PadicInt.toZModPow s y,PadicInt.toZModPow s z⟩

theorem times_code {a b : Two ℤ_[p]} {u v : Layer p s}
    (h : code s a u) (k : code s b v) : code s (a*b) (u*v) := by
  obtain ⟨x,y,z,t,h₁,h₂,h₃,h₄,rfl⟩ := h
  obtain ⟨X,Y,Z,T,k₁,k₂,k₃,k₄,rfl⟩ := k
  let m := (p:ℤ_[p])^s
  have he : PadicInt.toZModPow s m = 0 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine ⟨x+X+m^2*(z*X+x*T), y+Y+m^2*(t*Y+y*Z), z+Z+x*Y+m^2*z*Z,
    t+T+y*X+m^2*t*T,?_,?_,?_,?_,?_⟩
  · simp [mul_apply,Fin.sum_univ_two,h₁,h₂,k₁,k₃,m]; ring
  · simp [mul_apply,Fin.sum_univ_two,h₁,h₂,k₂,k₄,m]; ring
  · simp [mul_apply,Fin.sum_univ_two,h₃,h₄,k₁,k₃,m]; ring
  · simp [mul_apply,Fin.sum_univ_two,h₃,h₄,k₂,k₄,m]; ring
  ext <;> simp [he]

theorem tracks (s : ℕ) (w : FreeGroup Bool) : code s (rises p s w) (pi0 p s w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one,map_one]; exact ⟨0,0,0,0,by simp,by simp,by simp,by simp,by ext <;> simp⟩
  | of b =>
    simp only [rises,free,pi0,FreeGroup.lift_apply_of]
    cases b
    · exact ⟨0,1,0,0,by simp [unitri],by simp [unitri],by simp [unitri],by simp [unitri],
        by simp [point]⟩
    exact ⟨1,0,0,0,by simp [unitri],by simp [unitri],by simp [unitri],by simp [unitri],
      by simp [point]⟩
  | inv_of b _ =>
    simp only [rises,free,pi0,map_inv,FreeGroup.lift_apply_of,← u_neg]
    cases b
    · exact ⟨0,-1,0,0,by simp [unitri],by simp [unitri],by simp [unitri],by simp [unitri],
        by ext <;> simp [point]⟩
    exact ⟨-1,0,0,0,by simp [unitri],by simp [unitri],by simp [unitri],by simp [unitri],
      by ext <;> simp [point]⟩
  | mul a b ha hb => rw [map_mul,map_mul]; exact times_code ha hb

end Local
end PadicBetti.Single
