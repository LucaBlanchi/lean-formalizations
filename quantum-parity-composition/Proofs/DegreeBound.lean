module

public import Proofs.Universal

/-! A coordinate on which the last query is active gives a shorter
polynomial representation after toggling the corresponding bit. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A] {q : ℕ}

omit [Fintype A] in
theorem op_low (P : Op W) {v : Cube A → Vec W}
    (h : ∀ i, (fun x => v x i) ∈ low A q) (i : W) :
    (fun x => P (v x) i) ∈ low A q := by
  have he (w : Vec W) : P w i = ∑ j, P (basis j) i * w j := by
    have e : w = ∑ j, w j • basis j := by ext;simp [Finset.sum_apply,basis]
    conv => lhs;rw [e,map_sum]
    simp [Finset.sum_apply,mul_comm]
  have e : (fun x => P (v x) i) = ∑ j, P (basis j) i • (fun x => v x j) := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; exact he (v x)
  rw [e]
  exact (low A q).sum_mem fun j _ => (low A q).smul_mem _ (h j)

theorem Circuit.low {U : CircuitFn A W} (h : Circuit A W q U) (v : Vec W) :
    ∀ i, (fun x => U x v i) ∈ ParityComposition.low A (q+1) := by
  induction h with
  | start => exact fun i => low_constant _
  | free _ G ih => exact op_low G.act ih
  | @query q U _ P ih =>
    intro i
    have he : (fun x => P.step x (U x v) i) =
        (fun x => U x v i) + ∑ j, ((fun x => sign (x j)*P.part j (U x v) i) -
          (fun x => P.part j (U x v) i)) := by
      ext x
      simp only [Oracle.step,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Pi.sub_apply,sub_mul,one_mul]
    rw [he]
    apply Submodule.add_mem _ (low_mono (Nat.le_succ _) (ih i))
    apply Submodule.sum_mem
    intro j _
    have hj := op_low (P.part j) ih i
    exact Submodule.sub_mem _ (low_more hj j) (low_mono (Nat.le_succ _) hj)

theorem last_coordinate {g : Cube A → Bool} (hd : L₀ g = q+1) :
    ∃ i, (fun x => sign (x i) * sign (g x)) ∈ low A (q+1) := by
  have he := exact_L g
  rw [hd] at he
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hg⟩ := he
  obtain ⟨R,P,G,hR,hr⟩ := hU.ends
  have h (x : Cube A) : R x a = P.step x (sign (g x) • G.reverse.act b) := by
    have hh := congrArg G.reverse.act (hg x)
    rw [hr,G.reversed,map_smul] at hh
    rw [← hh,P.twice]
  have hu : ∃ i j, P.part i (G.reverse.act b) j ≠ 0 := by
    by_contra! hh
    have hzero (i : A) : P.part i (G.reverse.act b) = 0 := funext (hh i)
    have hq : phase g q := by
      refine ⟨W,hw,R,a,G.reverse.act b,hR,ha,(G.reverse.preserve _ _).trans hb,fun x => ?_⟩
      rw [h];simp [Oracle.step,hzero]
    have := Nat.sInf_le (s:={n | phase g n}) hq
    unfold L₀ at hd
    omega
  obtain ⟨i,j,hij⟩ := hu
  refine ⟨i,?_⟩
  have hpoly := op_low (P.part i) (hR.low a) j
  convert (low A (q+1)).smul_mem (P.part i (G.reverse.act b) j)⁻¹ hpoly using 1
  ext x
  rw [Pi.smul_apply,smul_eq_mul,h,P.projected,map_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  field_simp

theorem cost_pos {g : Cube A → Bool} (hg : ∃ x y, g x ≠ g y) : 0 < L₀ g := by
  by_contra! h
  have hp := exact_L g
  rw [Nat.eq_zero_of_le_zero h] at hp
  obtain ⟨W,hw,U,a,b,hU,_,hb,he⟩ := hp
  obtain ⟨G,hG⟩ := hU.constant
  have hsign (x : Cube A) : inner b (G.act a) = sign (g x) := by rw [← hG x,he,scale_right,hb,mul_one]
  obtain ⟨x,y,hxy⟩ := hg
  have heq := (hsign x).symm.trans (hsign y)
  cases hx : g x <;> cases hy : g y <;> simp [hx,hy] at heq hxy <;> norm_num at heq

end ParityComposition
