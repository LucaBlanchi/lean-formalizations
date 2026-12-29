module

public import Proofs.Angles
public import Proofs.Duality
import Mathlib.Tactic.Linarith

/-! Composition bounds by extraction and a phase workspace. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {q r d : ℕ} {ε : ℝ} {f : Cube A → Bool}
  {g : Cube B → Bool}

theorem ampl_L (f : Cube A → Bool) (he : 0 ≤ ε) : amplitude f ε (L f ε) := by
  obtain ⟨q,h⟩ := phase_exists f
  exact Nat.sInf_mem (s:={n | amplitude f ε n}) ⟨q,(phase_iff.mp h).mono le_rfl he⟩

theorem ampl_iff (he : 0 ≤ ε) : amplitude f ε q ↔ L f ε ≤ q :=
  ⟨fun h => Nat.sInf_le (s:={n | amplitude f ε n}) h,fun h => (ampl_L f he).mono h le_rfl⟩

theorem L_zero (f : Cube A → Bool) : L f 0 = L₀ f := by
  simp only [L,L₀,phase_iff]

theorem exact_L (f : Cube A → Bool) : phase f (L₀ f) := by
  rw [← L_zero,phase_iff]
  exact ampl_L _ le_rfl

theorem Q_half (f : Cube A → Bool) (he : 0 ≤ ε) : Q f ε = (L f ε + 1)/2 := by
  have h (r : ℕ) : decision f ε r ↔ L f ε ≤ 2*r := decision_iff.trans (ampl_iff he)
  have hc : decision f ε ((L f ε + 1)/2) := (h _).mpr (by omega)
  apply le_antisymm (Nat.sInf_le (s:={n | decision f ε n}) hc)
  have ha := (h (Q f ε)).mp (Nat.sInf_mem (s:={n | decision f ε n}) ⟨_,hc⟩)
  unfold Q at ha
  omega

theorem amp_lower (he : ε < 1/2) (h : amplitude (xorFn f g) ε q)
    {ψ : Vec (Cube B)} (hp : dual ψ d) (hs : ∀ y, ψ y * sign (g y) = |ψ y|) :
    d ≤ q ∧ amplitude f ε (q-d) := by
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hbnd⟩ := h
  have hh (x : Cube A) : 1-2*ε ≤ sign (f x)*(∑ y,ψ y * inner b (U (combine x y) a)) := by
    calc
      _ = ∑ y,|ψ y| *(1-2*ε) := by rw [← sum_mul,hp.1,one_mul]
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        apply (mul_le_mul_of_nonneg_left (hbnd (combine x y)) (abs_nonneg (ψ y))).trans
        change |ψ y| *(sign (Bool.xor (f x) (g y))*_) ≤ _
        rw [sign_xor,← hs]
        apply le_of_eq
        calc
          _ = sign (f x)*(ψ y * inner b (U (combine x y) a))*(sign (g y)*sign (g y)) := by ring
          _ = _ := by rw [sign_mul,mul_one]
  constructor
  · by_contra! hlt
    specialize hh (fun _ => false)
    rw [extract_zero hU hp hlt,mul_zero] at hh
    linarith
  obtain ⟨J,K,V,hJ,hK,hV,hentry⟩ := extract_all hU hp
  refine ⟨_,inferInstance,V,J a,K b,hV,(hJ a a).trans ha,(hK b b).trans hb,fun x => ?_⟩
  rw [hentry]
  exact hh x

theorem amp_upper (h : amplitude f ε q) (hg : phase g r) : amplitude (xorFn f g) ε (q+r) := by
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hf⟩ := h
  obtain ⟨I,hi,R,c,d,hR,hc,hd,hr⟩ := hg
  obtain ⟨V,hV,hv⟩ := hU.columns I
  obtain ⟨S,hS,hs⟩ := hR.rows W
  refine ⟨W × I,inferInstance,_,tensor a c,tensor b d,(hV.left B).append (hS.right A),
    by rw [tensor_inner,ha,hc,mul_one],by rw [tensor_inner,hb,hd,mul_one],fun z => ?_⟩
  rw [hv,hs,tensor_inner,hr,scale_right,hd,mul_one,xorFn,sign_xor,mul_mul_mul_comm,
    sign_mul,mul_one]
  exact hf _

theorem xor_bounds (f : Cube A → Bool) (g : Cube B → Bool) (h : 0 ≤ ε) (he : ε < 1/2) :
    L f ε + td g ≤ L (xorFn f g) ε ∧ L (xorFn f g) ε ≤ L f ε + L₀ g := by
  obtain ⟨ψ,hp,hs⟩ := dual_exists g
  obtain ⟨hle,hl⟩ := amp_lower he (ampl_L (xorFn f g) h) hp hs
  have hq := (ampl_iff h).mp hl
  exact ⟨by omega,(ampl_iff h).mp (amp_upper (ampl_L f h) (exact_L g))⟩

theorem witness (h : amplitude g ε q) (he : ε < 1/2) :
    ∃ u ∈ low B (q+1), strict g u := by
  by_contra! hn
  obtain ⟨ψ,hp,hs⟩ := dual_cone g hn
  let f : Cube Empty → Bool := fun _ => false
  have hu : amplitude (xorFn f g) ε q := by
    obtain ⟨W,hw,U,a,b,hU,ha,hb,hf⟩ := h
    exact ⟨W,hw,_,a,b,hU.right Empty,ha,hb,fun z => by simpa [f,xorFn] using hf (z ∘ .inr)⟩
  exact Nat.not_succ_le_self q (amp_lower he hu hp hs).1

theorem td_lower (g : Cube B → Bool) (h : 0 ≤ ε) (he : ε < 1/2) : td g ≤ L g ε :=
  Nat.sInf_le (s:={n | ∃ u ∈ low B (n+1), strict g u}) (witness (ampl_L g h) he)

end ParityComposition
