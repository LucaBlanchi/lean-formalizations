module

public import Proofs.UniformThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer from half as many bits and attainment of the restricted maximum. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Code Real Filter Topology
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B] {q n k : ℕ} {ε c : ℝ}

def restrictedCosts (n : ℕ) (ε : ℝ) :=
  {q : ℕ | ∃ f : Cube (Fin n) → Bool, sosCost f ≤ n/2 ∧ Q f ε = q}

theorem sos_at {f : Cube A → Bool} : sos f q ↔ sosCost f ≤ q := by
  constructor
  · intro h
    exact Nat.sInf_le (s:={n | sos f n}) h
  intro h
  have he : decision f 0 (Q f 0) := (decision_at le_rfl).mpr le_rfl
  have hh : sos f (sosCost f) := Nat.sInf_mem (s:={n | sos f n})
    ⟨_,relaxed.exact.mp he.relaxed⟩
  intro b
  obtain ⟨I,_,v,hv,he⟩ := hh b
  exact ⟨I,inferInstance,v,fun i => low_mono (Nat.succ_le_succ h) (hv i),he⟩

theorem transfer (f : Cube A → Bool) (e : A ≃ B) (h : sos f q) (he : 0 ≤ ε) :
    ∃ g : Cube B → Bool, sos g q ∧ Q f ε ≤ Q g ε := by
  let g (x : Cube B) := f (x ∘ e)
  refine ⟨g,fun b => ?_,?_⟩
  · obtain ⟨I,_,v,hv,hh⟩ := h b
    refine ⟨I,inferInstance,fun x => v (x ∘ e),fun i => ?_,fun x => hh _⟩
    exact substitute (fun x : Cube B => x ∘ e)
      (fun i => .inr ⟨e i,1,fun x => (one_mul _).symm⟩) (hv i)
  obtain ⟨W,_,U,a,M,hU,ha,hm,hf⟩ :=
    (decision_at (q:=Q g ε) (f:=g) he).mpr le_rfl
  apply (decision_at he).mp
  refine ⟨W,inferInstance,_,a,M,hU.rename e.symm,ha,hm,fun x => ?_⟩
  have hh : g (x ∘ e.symm) = f x := by simp [g,Function.comp_assoc]
  simpa only [hh] using hf (x ∘ e.symm)

theorem restricted_lower (hn : 4*k=n) (he : 0 ≤ ε) (he' : ε < 1/2) (hc : 0 < c)
    (f : Cube (Fin (2*k)) → Bool)
    (h : ((2*k:ℕ):ℝ)/2+c*min ((2*k:ℕ):ℝ) (√(((2*k:ℕ):ℝ)*log (1/ε))) ≤ Q f ε) :
    ∃ q ∈ restrictedCosts n ε, (n:ℝ)/2+c/2*min (n:ℝ) (√(n*log (1/ε))) ≤ q := by
  obtain ⟨hs,hq⟩ := Probe.restriction f (Fin (2*k)) (Fintype.card_fin _) (Fintype.card_fin _) he he'
  let e : (Fin (2*k) ⊕ Fin (2*k)) ≃ Fin n := Fintype.equivOfCardEq (by simp;omega)
  obtain ⟨g,hg,hg'⟩ := transfer _ e hs he
  rw [hq] at hg'
  refine ⟨Q g ε,⟨g,(sos_at.mp hg).trans (by omega),rfl⟩,?_⟩
  apply le_trans _ (Nat.cast_le.mpr hg')
  have hp : 0 ≤ log (1/ε) := by
    rcases he.eq_or_lt with h|h
    · simp [←h]
    exact log_nonneg ((one_le_div h).mpr (by linarith))
  have hs : √(n*log (1/ε)) ≤ 2*√(((2*k:ℕ):ℝ)*log (1/ε)) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity),←hn]
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp]
  have hmin : min (n:ℝ) (√(n*log (1/ε))) ≤
      2*min ((2*k:ℕ):ℝ) (√(((2*k:ℕ):ℝ)*log (1/ε))) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact min_le_min (by rw [←hn];push_cast;linarith) hs
  have hx := mul_le_mul_of_nonneg_left hmin hc.le
  have hy : (n:ℝ) = 4*k := by exact_mod_cast hn.symm
  push_cast at h hx ⊢
  linarith

theorem restricted_max {s : ℝ} (h : ∃ q ∈ restrictedCosts n ε,s ≤ q)
    (r : ℝ) (hu : ∀ f : Cube (Fin n) → Bool,(Q f ε:ℝ) ≤ r) :
    ∃ q,IsGreatest (restrictedCosts n ε) q ∧ s ≤ q ∧ (q:ℝ) ≤ r := by
  obtain ⟨x,hx,hx'⟩ := h
  have hf : (restrictedCosts n ε).Finite := by
    refine (Set.finite_range (fun f : Cube (Fin n) → Bool => Q f ε)).subset ?_
    rintro y ⟨f,_,rfl⟩
    exact ⟨f,rfl⟩
  let q := sSup (restrictedCosts n ε)
  have hq : IsGreatest (restrictedCosts n ε) q := Set.Nonempty.isGreatest_csSup ⟨x,hx⟩ hf
  refine ⟨q,hq,hx'.trans (Nat.cast_le.mpr (hq.2 hx)),?_⟩
  obtain ⟨g,_,hg⟩ := hq.1
  rw [←hg];exact hu _

end ParityComposition
