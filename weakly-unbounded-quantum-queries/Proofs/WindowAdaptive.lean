module

public import Proofs.WindowFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two paths have at most 2q nonzero blocks. Orthogonality kills the high frequencies. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} (L : Form V)


def point (x : Pair (Seq r s) V) := linear L x.1 x.2

omit [Fintype V] in
theorem grow_character (p : Option (Addr r s V)) (z : Pair (Seq r s) V) :
    ∃ y, used y ≤ used z+1 ∧ ∀ x, address (point L x) p * chi L z x = chi L y x := by
  cases p with
  | none => exact ⟨z,by omega,by simp [address]⟩
  | some p =>
    rcases p with ⟨((i|i)|i),u⟩
    · refine ⟨(Pi.single i u + z.1,z.2),?_,fun x => ?_⟩
      · unfold used;dsimp;have := grow z.1 i u;omega
      rw [chi,chi,Form.add,L.single,L.symm u,sign_add,mul_assoc]
      rfl
    · refine ⟨(z.1,Pi.single (Sum.inr i) u + z.2),?_,fun x => ?_⟩
      · unfold used;dsimp;have := grow z.2 (Sum.inr i) u;omega
      rw [chi,chi,Form.add,L.single,L.symm u,sign_add,mul_left_comm]
      rfl
    · refine ⟨(z.1,Pi.single (Sum.inl i) u + z.2),?_,fun x => ?_⟩
      · unfold used;dsimp;have := grow z.2 (Sum.inl i) u;omega
      rw [chi,chi,Form.add,L.single,L.symm u,sign_add,mul_left_comm]
      rfl

omit [Fintype V] in
theorem grow_path (p : Path (Addr r s V) q) (z : Pair (Seq r s) V) :
    ∃ y, used y ≤ used z+q ∧ ∀ x, phase p (point L x)*chi L z x = chi L y x := by
  induction q with
  | zero => exact ⟨z,by simp,by simp [phase]⟩
  | succ q ih =>
    obtain ⟨y,h,e⟩ := ih (fun i => p i.succ)
    obtain ⟨u,h',e'⟩ := grow_character L (p 0) y
    exact ⟨u,by omega, fun x => by rw [phase_split,mul_assoc,e,e']⟩

theorem dual {p : Signal (Addr r s V)} (h : adaptive _ q p)
    (w : Pair (Seq r s) V → ℝ)
    (hw : ∀ z ∈ short (2*q) (Seq r s) V, ∑ x, w x * chi L z x = 0) :
    ∑ x, w x * p (point L x) = 0 := by
  unfold adaptive at h
  induction h with
  | average g _ _ u _ ih =>
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by simp only [mul_left_comm _ (g i),←mul_sum,ih,mul_zero]
  | pure h =>
    obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := h
    obtain ⟨a,ha⟩ := expand_run hu
    obtain ⟨b,hb⟩ := expand_run hv
    simp only [ha.expr,inner_sum,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have he (x) : inner (a i) (v (point L x)) = ∑ j, phase j (point L x)*inner (b j) (a i) := by
      rw [inner_comm,hb.expr,inner_sum]
    simp only [he,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨z,hz,ez⟩ := grow_path L j 0
    obtain ⟨y,hy,ey⟩ := grow_path L i z
    have e : y ∈ short (2*q) (Seq r s) V := by
      have : used (0:Pair (Seq r s) V) = 0 := by simp [used,size]
      simpa [short,used,size] using
        (show used y ≤ 2*q by omega)
    simp only [chi_zero,mul_one] at ez
    simp only [ez,←mul_assoc,ey]
    rw [←sum_mul,hw y e,zero_mul]

set_option maxHeartbeats 800000 in
theorem adaptive_concentration {b : ℝ} (h : feasible (adaptive _) (fn (r:=r) (s:=s) L) q b) :
    (Fintype.card (Seq r s → V):ℝ)*b ≤ Real.sqrt (#(short (2*q) (Seq r s) V)) := by
  obtain ⟨hb,_,p,hp,e⟩ := h
  let T := Pair (Seq r s) V
  let N := (Fintype.card T:ℝ)
  let d := proj L (pref (r:=r) (s:=s)) (2*q)
  let g (x : T) := p (point L x)
  let K := (#(short (2*q) (Seq r s) V):ℝ)
  have he : ∑ x, d x*g x = N*∑ x, tri L pref x*g x := by
    have hu := dual L hp (fun x => d x-N*tri L pref x) (by
      intro z hz
      simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,d]
      exact sub_eq_zero.mpr ((proj_eval L pref z hz).trans (mul_comm _ _)))
    simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum] at hu
    exact sub_eq_zero.mp hu
  have hh : N * b ≤ ∑ x, tri L pref x*g x := by
    have hx (x : T) : b ≤ tri L pref x*g x := by
      simpa only [tri,g,point,lin_ans] using e (point L x)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun x _ => hx x
  have ht : ∑ x, g x^2 ≤ N := by
    have hx (x : T) : g x^2 ≤ (1:ℝ) := by
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (adaptive_bound hp _) 2).trans (by norm_num)
    simpa using sum_le_sum (s:=univ) fun x _ => hx x
  have hc : ∑ x, d x*g x ≤ Real.sqrt (K*N^2)*Real.sqrt N :=
    (Real.sum_mul_le_sqrt_mul_sqrt univ d g).trans (mul_le_mul
      (Real.sqrt_le_sqrt (proj_sq L pref_inj)) (Real.sqrt_le_sqrt ht) (by positivity) (by positivity))
  rw [he, Real.sqrt_mul (by unfold K; positivity),Real.sqrt_sq (by unfold N; positivity),
    mul_comm _ N,mul_assoc N] at hc
  have hh' := hh.trans (le_of_mul_le_mul_left hc (by unfold N;positivity))
  let M := (Fintype.card (Seq r s → V):ℝ)
  have en : N = M^2 := by rw [sq];unfold N M T Pair;rw [Fintype.card_prod,Nat.cast_mul]
  rw [en,Real.sqrt_sq (by unfold M;positivity),sq,mul_assoc,mul_comm _ M] at hh'
  exact le_of_mul_le_mul_left hh' (by unfold M;positivity)

end WeakQueries.Window
