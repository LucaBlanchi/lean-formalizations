module
public import Proofs.RotorTop
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

open Real
open scoped Real

/-- Symmetric cosine profile on n+1 sites, with one loop of weight c
at each end. -/
def profile (n : ℕ) (t : ℝ) (i : Pos n) := cos ((2*i.val-(n:ℝ))*t)

theorem path_mode {t c : ℝ} (ht : 0 < t) (hn : (n:ℝ)*t < π/2)
    (he : cos (((n:ℝ)+2)*t) = c*cos (n*t)) :
    PathMode n c (2*cos (2*t)) (profile n t) := by
  let L (i : Pos n) := cos ((2*i.val-(n:ℝ)-2)*t)
  let R (i : Pos n) := cos ((2*i.val-(n:ℝ)+2)*t)
  let v := profile n t
  have pos (i : Pos n) : 0 < v i := by
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) ht.le]
  have sum (i : Pos n) : L i + R i = 2*cos (2*t)*v i := by
    unfold L R v profile
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  have left : L 0 = c*v 0 := by
    unfold L v profile
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_sub,neg_mul,cos_neg]
    rw [show -(n:ℝ)-2 = -((n:ℝ)+2) by ring,neg_mul,cos_neg,he]
  have right : R (Fin.last n) = c*v (Fin.last n) := by
    unfold R v profile
    rw [Fin.val_last,show 2*(n:ℝ)-n = n by ring,he]
  have prev (i : Fin n) : L i.succ = v i.castSucc := by
    unfold L v profile
    rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ];ring_nf
  have next (i : Fin n) : R i.castSucc = v i.succ := by
    unfold R v profile
    rw [Fin.val_succ,Fin.val_castSucc,Nat.cast_succ];ring_nf
  refine ⟨pos,?_⟩
  intro z
  have h : (∑ i, L i * z i) + (∑ i, R i * z i) = 2*cos (2*t)*∑ i, v i*z i := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_mul,sum,mul_assoc]
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => R i * z i),left,right] at h
  simp_rw [prev,next] at h
  unfold v at h
  linarith

def angle (n : ℕ) (u : ℝ) := π / (2*((n:ℝ)+2+u))
def height (n : ℕ) (u : ℝ) := 2*cos (2*angle n u)

theorem angle_eq {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ((n:ℝ)+2+u)*angle n u = π/2 := by
  unfold angle
  field_simp

theorem height_mode {u : ℝ} (hu : 0 < u) (n : ℕ) :
    PathMode n (sin (u*angle n u)/sin ((2+u)*angle n u)) (height n u)
      (profile n (angle n u)) := by
  have hp : 0 < angle n u := by unfold angle;positivity
  have he := angle_eq hu n
  have hn : (n:ℝ)*angle n u < π/2 := by nlinarith
  apply path_mode hp hn
  have e : (n+2:ℝ)*angle n u = π/2-u*angle n u := by linarith
  have e' : (n:ℝ)*angle n u = π/2-(2+u)*angle n u := by linarith
  have hs : 0 < sin ((2+u)*angle n u) := by
    rw [← Real.cos_pi_div_two_sub,← e']
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le],hn⟩
  rw [e,e',cos_pi_div_two_sub,cos_pi_div_two_sub,div_mul_cancel₀ _ hs.ne']

end Rotor
end
end SpectralRadii.Walk
