module

public import Proofs.Single.Coordinates

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]

lemma full_pi0 (p s : ℕ) [Fact p.Prime] : Function.Surjective (pi0 p s) := by
  let G := (pi0 p s).range
  have he (n : ℕ) : (⟨n,0,0⟩ : Layer p s) ∈ G ∧ (⟨0,n,0⟩ : Layer p s) ∈ G := by
    induction n with
    | zero => simp only [Nat.cast_zero]; exact ⟨G.one_mem,G.one_mem⟩
    | succ n ih =>
      have u (b : Bool) : point p s b ∈ G := ⟨of b,FreeGroup.lift_apply_of⟩
      have h₁ : (⟨n,0,0⟩ : Layer p s) * point p s true = ⟨n+1,0,0⟩ := by ext <;> simp [point]
      have h₂ : (⟨0,n,0⟩ : Layer p s) * point p s false = ⟨0,n+1,0⟩ := by ext <;> simp [point]
      rw [Nat.cast_succ,← h₁,← h₂]
      exact ⟨G.mul_mem ih.1 (u _),G.mul_mem ih.2 (u _)⟩
  have ht (x : Resid p s) : (⟨x,0,0⟩ : Layer p s) ∈ G ∧ (⟨0,x,0⟩ : Layer p s) ∈ G := by
    simpa [Resid] using he x.val
  rintro ⟨x,y,z⟩
  let a : Layer p s := ⟨z,0,0⟩
  let b : Layer p s := ⟨0,1,0⟩
  have hc : (a*b*a⁻¹*b⁻¹) ∈ G := G.mul_mem (G.mul_mem (G.mul_mem
    (ht z).1 (ht 1).2) (G.inv_mem (ht z).1)) (G.inv_mem (ht 1).2)
  have hz : (⟨0,y,0⟩ : Layer p s) * ⟨x,0,0⟩ * (a*b*a⁻¹*b⁻¹) = ⟨x,y,z⟩ := by
    ext <;> simp [a,b]
  change _ ∈ G
  rw [← hz]
  exact G.mul_mem (G.mul_mem (ht _).2 (ht _).1) hc

lemma divisible {g : Two ℤ_[p]} {x : ℤ_[p]} {i : ℕ} (hi : i ≤ 2*s)
    (h : proj p (3*s) g = 1) {a b : Fin 2}
    (hu : g.val a b = (1:Mat p) a b + (p:ℤ_[p])^i*x) :
    PadicInt.toZModPow s x = 0 := by
  obtain ⟨A,hA⟩ := (congruent _ _).mp h
  rw [hA,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_right_inj] at hu
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine ⟨(p:ℤ_[p])^(3*s-i-s)*A a b,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i (show (p:ℤ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero))
  rw [← hu,← mul_assoc,← mul_assoc,← pow_add,← pow_add,show i+s+(3*s-i-s)=3*s by omega]

lemma kernel {w : FreeGroup Bool} (h : proj p (3*s) (rises p s w) = 1) :
    pi0 p s w = 1 := by
  obtain ⟨x,y,z,t,h₁,h₂,h₃,_,hu⟩ := tracks (p:=p) s w
  rw [hu]
  apply Heis.ext
  · exact divisible (i:=s) (a:=0) (b:=1) (by omega) h (by simpa using h₂)
  · exact divisible (i:=s) (a:=1) (b:=0) (by omega) h (by simpa using h₃)
  · exact divisible (i:=2*s) (a:=0) (b:=0) le_rfl h (by rw [mul_comm 2,pow_mul]; simpa using h₁)

end Local
end PadicBetti.Single
