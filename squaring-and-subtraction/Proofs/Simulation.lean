module

public import Proofs.Family
public import Proofs.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Linear overhead near the signed growth bound, uniform in the program. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical



structure Instance (f k : ℕ) where
  a : ℕ → ℤ
  t : ℕ
  p : Fin k → ℕ
  hp : ∀ i,p i ≤ t
  ha : Program a t
  hf : errors a t ≤ f

theorem finite_outputs (f k : ℕ) :
    ∃ C : ℕ, ∀ {a : ℕ → ℤ} {t : ℕ}, Program a t → errors a t ≤ f →
    ∀ p : Fin k → ℕ,(∀ j,p j ≤ t) → ∃ s≤3*t+C,∃ b,Chain b s ∧
      ∀ j,a (p j)=0 ∨ ∃ l≤s,b l=(a (p j)).natAbs := by
  let I := Instance f k
  let A (i : I) := i.a
  let T (i : I) := i.t
  let U (j : Fin k) (i : I) := i.p j
  obtain ⟨R,H,hr⟩ := registers (a:=A) (t:=T) (fun i => i.ha) f (fun i => i.hf)
    (List.ofFn U) (by
      intro u hu
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
      exact fun i => i.hp j)
  obtain ⟨C,hC⟩ := H.cost ((List.ofFn U).map (reg A)) (by
    intro x hx;obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact hr _ hu)
  refine ⟨C,?_⟩
  intro a t ha hf p hp
  let i : I := ⟨a,t,p,hp,ha,hf⟩
  obtain ⟨s,hs,S,⟨b,hb,h'⟩,_,h₁⟩ := hC i
  refine ⟨s,hs,b,hb,?_⟩
  intro j
  have he : (a (p j)).natAbs ∈ S := h₁ _ (List.mem_map.mpr ⟨U j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩)
  exact (h' _ he).imp_left Int.natAbs_eq_zero.mp

theorem signed_linear (D : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ,1 < n → (tau n:ℝ) - Real.logb 2 (Real.logb 2 n) ≤ D →
      length n ≤ 3*tau n+C := by
  obtain ⟨f,hf⟩ := enough D
  obtain ⟨C,hC⟩ := finite_outputs f 1
  refine ⟨C,?_⟩
  intro n hn hd
  obtain ⟨a,ha,he,h⟩ := signed_min (show 0<n by omega)
  have he' : mag a (tau n) = n := by simp [mag,he]
  have ha' : Program a (tau n) := ⟨ha,h⟩
  obtain ⟨s,hs,b,hb,hmem⟩ := hC ha' (hf ha' (by rwa [he']) (by rw [he'];exact hd))
    (fun _ => tau n) (fun _ => le_rfl)
  have hm := hmem 0
  simp only [he,Int.natCast_eq_zero,Int.natAbs_natCast] at hm
  rcases hm with he|⟨i,hi,e⟩
  · omega
  exact (Reaches.le (n:=n) (r:=i) ⟨b,hb.take hi,e⟩).trans (hi.trans hs)

end AMC.Simulation
