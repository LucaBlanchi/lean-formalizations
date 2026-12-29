module

public import Proofs

/-! Composition in the real phase-query model. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W : Type} [Fintype A] [Fintype B] [Fintype W]

theorem extraction {t d : ℕ} {ψ : Vec (Cube B)} {U : CircuitFn (A ⊕ B) W}
    (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (J K : Vec W →ₗ[ℝ] Vec (Cube B × W)) (V : CircuitFn A (Cube B × W)),
      (∀ u v, inner (J u) (J v) = inner u v) ∧
      (∀ u v, inner (K u) (K v) = inner u v) ∧ Circuit A (Cube B × W) (t-d) V ∧
      ∀ x v w, inner (K w) (V x (J v)) = ∑ y, ψ y*inner w (U (combine x y) v) := by
  exact extract_all hU h

theorem cancellation {t d : ℕ} {ψ : Vec (Cube B)} {U : CircuitFn (A ⊕ B) W}
    (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) (ht : t < d)
    (x : Cube A) (v w : Vec W) : ∑ y, ψ y*inner w (U (combine x y) v) = 0 := by
  exact extract_zero hU h ht x v w

theorem costs (f : Cube A → Bool) {ε : ℝ} (h : 0 ≤ ε) :
    amplitude f ε (L f ε) ∧ phase f (L₀ f) ∧ decision f ε (Q f ε) ∧
    L f 0 = L₀ f ∧ Q f ε = (L f ε+1)/2 := by
  refine ⟨ampl_L f h,exact_L f,?_,L_zero f,Q_half f h⟩
  rw [decision_iff,ampl_iff h,Q_half _ h];omega

theorem threshold (g : Cube B → Bool) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1/2 → td g ≤ L g ε) ∧
    (∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧ L g ε = td g) := by
  exact ⟨fun _ => td_lower g,td_attained g⟩

theorem xor_inequalities (f : Cube A → Bool) (g : Cube B → Bool) {ε : ℝ}
    (h : 0 ≤ ε) (he : ε < 1/2) :
    L f ε + td g ≤ L (xorFn f g) ε ∧ L (xorFn f g) ε ≤ L f ε + L₀ g := by
  exact xor_bounds f g h he

theorem parity_costs (f : Cube A → Bool) (B : Type) [Fintype B] {ε : ℝ}
    (h : 0 ≤ ε) (he : ε < 1/2) :
    td (parity B) = Fintype.card B ∧ L₀ (parity B) = Fintype.card B ∧
      L (xorFn f (parity B)) ε = L f ε + Fintype.card B := by
  exact ⟨(parity_bounds B).1,(parity_bounds B).2,parity_add f B h he⟩

theorem parity_errors (f : Cube A → Bool) {m : ℕ} (hB : Fintype.card B = 2*m) (r : ℕ) :
    error (xorFn f (parity B)) (r+m) = error f r := by
  exact parity_error f hB r

theorem additive_phase_block (g : Cube B → Bool) (d : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      L (xorFn f g) ε = L f ε + d) ↔ td g = d ∧ L₀ g = d := by
  exact universal_L g d

theorem additive_block (g : Cube B → Bool) (m : ℕ) :
    (∀ (A : Type) [Fintype A] (f : Cube A → Bool) (ε : ℝ), 0 ≤ ε → ε < 1/2 →
      Q (xorFn f g) ε = Q f ε + m) ↔ td g = 2*m ∧ L₀ g = 2*m := by
  exact universal_Q g m

theorem approximate_bound (f : Cube A → Bool) (g : Cube B → Bool) {ε δ : ℝ} {d : ℕ}
    (hε : 0 ≤ ε) (h : ε < 1/2) (hδ : 0 < δ) (k : δ < 1/2) (hk : ε + (1-ε)*δ < 1/2)
    (hd : ∀ u ∈ low B d, ¬ ∀ x, |sign (g x)-u x| ≤ 1-2*δ) :
    L f (ε+(1-ε)*δ) + d ≤ L (xorFn f g) ε := by
  exact approximate f g hε h hδ k hk hd

theorem transitive_case (g : Cube A → Bool) (hne : ∃ x y, g x ≠ g y)
    (ht : ∀ i j, ∃ e : A ≃ A, e i = j ∧ ∀ x : Cube A, g (x ∘ e) = g x)
    (hd : td g = L₀ g) :
    ∃ b, ∀ x, g x = Bool.xor (parity A x) b := by
  exact transitive g hne ht hd

theorem phase_limit (A : Type) [Fintype A] [Nonempty A] :
    (∀ g : Cube A → Bool, L₀ g ≤ 2*Fintype.card A-1) ∧
      L₀ (conjunction A) = 2*Fintype.card A-1 := by
  exact ⟨fun g => universal_phase g,and_cost A⟩

theorem exact_separation (A B : Type) [Fintype A] [Fintype B] [Nonempty A] :
    Q (xorFn (conjunction A) (parity B)) 0 = Fintype.card A + Fintype.card B/2 ∧
    sosCost (xorFn (conjunction A) (parity B)) =
      max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2) ∧
    sos (xorFn (conjunction A) (parity B))
      (max (Fintype.card A) ((Fintype.card A + Fintype.card B + 1)/2)) := by
  exact ⟨and_parity A B,sos_exact A B,sos_upper A B⟩

theorem fourier_stable (A : Type) [Fintype A] [Nonempty A] {t : ℕ} (ht : 2*Fintype.card A-1 ≤ t)
    (p : Vec (Cube A)) (r : ℝ) :
    FourierBound p t r ↔ ∀ x, |p x| ≤ r := by
  exact (Probe.duality _ _).trans (Probe.stabilization ht _ _)

theorem fourier_sharp {n t : ℕ} (a : n ≤ t) (b : t < 2*n-1) :
    ∃ (I : Type) (_ : Fintype I) (f : Cube I → Bool), Fintype.card I = n ∧
      ¬ FourierBound (fun x => sign (f x)) t 1 ∧ FourierBound (fun x => sign (f x)) (t+1) 1 := by
  simpa only [Probe.duality] using Probe.sharp_drop a b

theorem balanced_squares (f : Cube A → Bool) (B : Type) [Fintype B] {q : ℕ}
    (hA : Fintype.card A = 2*q) (hB : Fintype.card B = 2*q) {ε : ℝ} (p : 0 ≤ ε) (k : ε < 1/2) :
    sos (xorFn f (parity B)) (2*q) ∧ Q (xorFn f (parity B)) ε = Q f ε + q := by
  exact Probe.restriction f B hA hB p k

open scoped symmDiff

theorem code_bounds [DecidableEq A] {D : Finset (Finset A)} {r l : ℕ}
    (h : Code.lin D) (hd : 1 < #D) (hl : l ≤ #D) (p : 0 < l)
    (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (s : Finset A) (hs : #{u ∈ D | #(u ∆ s) ≤ r} = l) :
    (#D-l:ℝ)/((#D-l:ℝ)+(#D-1:ℝ)*l) ≤ error (Code.test D) r ∧
      error (Code.test D) r ≤ (#D-l:ℝ)^2/((#D-l:ℝ)^2+l^2) := by
  exact ⟨Code.error_lower h hm hl hd,Code.error_upper h s hs p⟩

theorem leakage_bound [DecidableEq A] {D : Finset (Finset A)} {r l : ℕ} {ε : ℝ}
    (h : Code.lin D) (hm : ∀ s : Finset A, #{u ∈ D | #(u ∆ s) ≤ r} ≤ l)
    (hl : l ≤ #D) (f : Cube A → Vec W) (hf : ∀ i, (fun x => f x i) ∈ low A (r+1))
    (hf₁ : ∀ x, Code.test D x = true → 1-ε ≤ inner (f x) (f x))
    (hf₀ : ∀ x, Code.test D x = false → inner (f x) (f x) ≤ ε) :
    (#D-l:ℝ)*(1-ε) ≤ (#D-1:ℝ)*l*ε := by
  exact Code.leakage h hm hl f hf hf₁ hf₀

open Real Filter Topology
open Code

theorem code_gap {a b q r : ℕ} (u : 0 < a) (l : q < a) (v : 2*b ≤ q) (e : r+b = q)
    (p₁ : 0 < tail a r) (p₂ : tail a r ≤ 1/2) (y : 16*a*tail a q ≤ tail a r^2) :
    ∃ E : Finset (Finset (Fin a)), #E ≤ a ∧
      sos (xorFn (test E) (parity (Fin (2*b)))) q ∧
      tail a r^2/(8*a:ℝ)^2 ≤ error (xorFn (test E) (parity (Fin (2*b)))) q ∧
      error (xorFn (test E) (parity (Fin (2*b)))) q ≤ 4*tail a r^2 := by
  exact Code.finite_gap u l v e p₁ p₂ y

theorem error_exponent (q : ℕ → ℕ)
    (p : Tendsto (fun n => (2*(q n:ℝ)-n)/√(n*log n)) atTop atTop)
    (z : Tendsto (fun n => (2*(q n:ℝ)-n)/n) atTop (𝓝 0)) :
    let b := fun n => 2*q n-n
    let a := fun n => n-2*b n
    ∃ E : ∀ n, Finset (Finset (Fin (a n))),
      let f := fun n => xorFn (test (E n)) (parity (Fin (2*b n)))
      (∀ᶠ n in atTop, a n + 2*b n = n ∧ #(E n) ≤ a n ∧ sos (f n) (q n) ∧
        0 < error (f n) (q n) ∧ 0 < tail n (q n) ∧ tail n (q n) < 1) ∧
      Tendsto (fun n => log (error (f n) (q n)) / log (tail n (q n))) atTop (𝓝 2) := by
  exact Code.vanishing_gap q p z

end ParityComposition
