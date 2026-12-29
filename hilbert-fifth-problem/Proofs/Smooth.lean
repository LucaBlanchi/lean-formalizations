module
public import Proofs.Ramp
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

structure Window (U : Set G) : Prop where
  openSet : IsOpen U
  sym : U⁻¹ = U
  one : (1:G) ∈ U
  compact : IsCompact (closure U)

def Control (U V Q : Set G) (w : G → ℝ) (a ε : ℝ) (f : G → ℝ) :=
  f 1 = 1 ∧ (∀ x ∉ U^3, f x = 0) ∧
  ∀ q ∈ Q, ∀ x : G, ∀ n : ℕ, (∀ i < n, q^i ∈ V) →
    n*|f (q*x) - f x| ≤ 2 + n*(ε*(w q/a))

theorem smooth (u : Window U) {ε : ℝ} (p : 0 < ε) :
    ∃ V ∈ 𝓝 (1:G), ∀ (Q : Set G) (w : G → ℝ) (a : ℝ), Cut U Q w a →
      ∃ f : G → ℝ, Control U V Q w a ε f := by
  let _ := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨W,c,i,t⟩ := exists_compact_subset u.openSet u.one
  have b : 0 < μ.real W := ENNReal.toReal_pos
    (μ.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp i)).ne' c.measure_lt_top.ne
  obtain ⟨V,hv,h⟩ := orbit c t u.sym u.compact (u.openSet.mem_nhds u.one) (mul_pos p b)
  refine ⟨V,hv,fun Q w a z => ⟨fun x => avg W (ramp U Q w a) x / μ.real W,?_,?_,?_⟩⟩
  · have eq : avg W (ramp U Q w a) 1 = μ.real W := by
      unfold avg
      rw [one_smul]
      have r : Set.EqOn (ramp U Q w a) (fun _ => 1) W := fun _ e => z.flat (t e)
      rw [setIntegral_congr_fun c.measurableSet r,setIntegral_const,smul_eq_mul,mul_one]
    exact (congrArg (· / μ.real W) eq).trans (div_self b.ne')
  · intro x hx
    simp only [vanish c t u.sym _ z.off hx,zero_div]
  intro q hq x n hn
  have k := h _ (z.borel u.openSet) z.high z.off q x _ (z.lip q hq) n hn
  rw [← sub_div,abs_div,abs_of_pos b,← mul_div_assoc,div_le_iff₀ b]
  exact k.trans_eq (by unfold μ; ring)

omit [LocallyCompactSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem travel (Q : Set G) (w : G → ℝ) (f : G → ℝ) (C : ℝ)
    (k : ∀ q ∈ Q, ∀ x : G, |f (q*x)-f x| ≤ C*w q) (l : List G) (h : letters Q l) :
    |f l.prod - f 1| ≤ C*cost w l := by
  induction l with
  | nil => simp [cost]
  | cons g l ih =>
    rw [List.prod_cons,show cost w (g::l) = w g + cost w l from rfl,mul_add]
    exact (abs_sub_le _ (f l.prod) _).trans (add_le_add (k g (h g (by simp)) _)
      (ih fun q hq => h q (by simp [hq])))

end Gleason
