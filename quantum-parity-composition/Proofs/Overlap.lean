module
public import Proofs.Leakage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Decision by a real projective measurement with an adjustable acceptance coefficient. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


def reflector (u : Vec W) (hu : inner u u = 1) : Gate W where
  act := LinearMap.id - (2:ℝ) • (dot W u).smulRight u
  preserve v w := by
    change inner (v-(2:ℝ) • inner u v • u) (w-(2:ℝ) • inner u w • u) = _
    simp only [sub_left,sub_right,scale_left,scale_right,hu,symm v u]
    ring

theorem reflect_twice (u : Vec W) (hu : inner u u = 1) (v : Vec W) :
    (reflector u hu).act ((reflector u hu).act v) = v := by
  let w := v-(2:ℝ) • inner u v • u
  change w-(2:ℝ) • inner u w • u = v
  unfold w
  rw [sub_right,scale_right,scale_right,hu,mul_one]
  ext;simp;ring

omit [DecidableEq A] in
theorem adjusted {U : CircuitFn A W} (h : Circuit A W q U) (v : Vec W)
    (hv : inner v v = 1) (f : Cube A → Bool) (m l : ℝ) (hl : 0 < l)
    (yes : ∀ x, f x = true → (l * inner v (U x v))^2 = l^2)
    (no : ∀ x, f x = false → (l * inner v (U x v))^2 ≤ m^2) :
    decision f (m^2/(m^2+l^2)) q := by
  let b : Vec Bool := fun z => if z then l else m
  have h₀ : inner b b = m^2+l^2 := by simp [inner,b,sq,add_comm]
  have z : 0 < m^2+l^2 := by positivity
  have hb : b ≠ 0 := by intro e;rw [e,zero_left] at h₀;linarith
  obtain ⟨_,hn⟩ := normalize hb
  obtain ⟨V,hV,e⟩ := h.rows Bool
  let c := tensor (factor b • b) v
  let u := tensor (basis true) v
  have hc : inner c c = 1 := by rw [tensor_inner,hn,hv,one_mul]
  have hu : inner u u = 1 := by rw [tensor_inner,basis_norm,hv,one_mul]
  refine ⟨_,inferInstance,V,c,reflector u hu,hV,hc,reflect_twice u hu,fun x => ?_⟩
  have g : inner u (V x c) = factor b * (l * inner v (U x v)) := by
    unfold c u;rw [e,tensor_inner,basis_left,Pi.smul_apply,smul_eq_mul,mul_assoc];rfl
  change 1-2*_ ≤ sign (f x)*inner (V x c) (V x c-(2:ℝ) • inner u (V x c) • u)
  have he : factor b * factor b = (m^2+l^2)⁻¹ := by
    rw [factor,h₀,← mul_inv,Real.mul_self_sqrt z.le]
  have t : inner u (V x c) * inner u (V x c) = (l * inner v (U x v))^2 / (m^2+l^2) := by
    rw [g,mul_mul_mul_comm,he,div_eq_mul_inv,sq (l*_)]
    ring
  rw [sub_right,scale_right,scale_right,symm (V x c) u,t,hV.norm,hc]
  cases hx : f x
  · rw [sign_false]
    field_simp
    linarith [no x hx]
  rw [sign_true,yes x hx]
  field_simp
  linarith

omit [DecidableEq A] in
theorem synthesis (s : Finset A) (h : #s ≤ q) :
    ∃ U, Circuit A Unit q U ∧ ∀ x, U x 1 () = mask s x := by
  let e := (Fintype.equivFin ↥s).symm
  obtain ⟨U,hU,hu⟩ := char_circuit (fun i => (e i).val)
  refine ⟨U,hU.pad (by simpa),fun x => ?_⟩
  rw [hu,character,mask,← prod_coe_sort s]
  exact e.prod_comp fun i => sign (x i.val)

omit [DecidableEq A] in
theorem synthesis_sum (T : Finset (Finset A)) (p : 0 < #T) (h : ∀ t ∈ T, #t ≤ q) :
    ∃ (W : Type) (_ : Fintype W) (U : CircuitFn A W) (v : Vec W), Circuit A W q U ∧
      inner v v = 1 ∧ ∀ x, (#T:ℝ) * inner v (U x v) = ∑ t ∈ T, mask t x := by
  choose U hU he using fun i : ↥T => synthesis i.val (h _ i.property)
  let a := (1:Vec (↥T × Unit))
  have g : inner a a = (#T:ℝ) := by simp [a,inner]
  have l : 0 < (#T:ℝ) := by positivity
  have r : a ≠ 0 := by intro e;rw [e,zero_left] at g;linarith
  have e := bundled U hU
  refine ⟨_,inferInstance,_,_,e,(normalize r).2,fun x => ?_⟩
  obtain ⟨G,hG⟩ := e.gate x
  rw [hG,map_smul,scale_left,scale_right,← mul_assoc (factor a),← hG,
    factor,← mul_inv,g,Real.mul_self_sqrt l.le,← mul_assoc,mul_inv_cancel₀ l.ne',one_mul]
  rw [inner,Fintype.sum_prod_type,← sum_coe_sort T]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_unique];exact (one_mul _).trans (he i x)

end Code
end ParityComposition
