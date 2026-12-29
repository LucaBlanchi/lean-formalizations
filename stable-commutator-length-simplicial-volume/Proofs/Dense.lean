module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Set TopologicalSpace

abbrev V := Fin 4 → ℝ
abbrev Z := (Fin 4 → ℤ) × ℤ
abbrev W := V × ℝ

def point (z : Z) : W := (fun i => (z.1 i : ℝ), z.2)

def proj (a : V) : W →ₗ[ℝ] V where
  toFun x := x.1 + x.2 • a
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

theorem proj_zero (a : V) (x : W) :
    proj a x = 0 ↔ ∃ t : ℝ, x = t • (-a,(1 : ℝ)) := by
  change x.1 + x.2 • a = 0 ↔ _
  constructor
  · intro h
    exact ⟨x.2,Prod.ext (by simp [eq_neg_of_add_eq_zero_left h]) (by simp)⟩
  · rintro ⟨t,rfl⟩
    simp

def hits (y : V) (r : ℝ) : Set V :=
  ⋃ z : Z, (fun a => proj a (point z)) ⁻¹' Metric.ball y r

theorem hits_open (y : V) (r : ℝ) : IsOpen (hits y r) := by
  refine isOpen_iUnion fun z => Metric.isOpen_ball.preimage ?_
  change Continuous (fun a : V => (point z).1 + (point z).2 • a)
  fun_prop

theorem hits_dense (y : V) {r : ℝ} (hr : 0 < r) : Dense (hits y r) := by
  apply Metric.dense_iff.mpr
  intro a ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 1 / ε).trans hn
  let v : Fin 4 → ℤ := fun i => ⌊y i - n * a i⌋
  let b : V := fun i => (y i - v i) / n
  refine ⟨b,?_,mem_iUnion.mpr ⟨(v,n),?_⟩⟩
  · rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
    intro i
    change ‖(y i - v i) / n - a i‖ < ε
    have h₀ : (v i : ℝ) ≤ y i - n * a i := Int.floor_le _
    have h₁ : y i - n * a i < (v i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [Real.norm_eq_abs,abs_lt]
    have hnε := (div_lt_iff₀ hε).mp hn
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ hn']; nlinarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ hn']; nlinarith
  · have e : proj b (point (v,n)) = y := by
      ext i
      change (v i : ℝ) + ((n : ℤ) : ℝ) * ((y i - v i) / n) = y i
      push_cast
      field_simp
      ring
    exact mem_preimage.mpr (e.symm ▸ Metric.mem_ball_self hr)

theorem dense_projection : ∃ a : V, DenseRange (fun z => proj a (point z)) := by
  let U := fun p : ℕ × ℕ => hits (denseSeq V p.1) (1/((p.2:ℝ)+1))
  have hd : Dense (⋂ p, U p) := dense_iInter_of_isOpen
    (fun _ => hits_open _ _) (fun _ => hits_dense _ (by positivity))
  obtain ⟨a,ha⟩ := hd.nonempty
  refine ⟨a,Metric.denseRange_iff.mpr ?_⟩
  intro x r hr
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq V) x (r/2) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (2/r)
  have h : 1/((m:ℝ)+1) < r/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hr).mp hm]
  obtain ⟨z,hz⟩ := mem_iUnion.mp (show a ∈ hits (denseSeq V n) (1/((m:ℝ)+1)) from
    mem_iInter.mp ha (n,m))
  have h' := (Metric.mem_ball.mp hz).trans h
  rw [dist_comm] at h'
  exact ⟨z,(dist_triangle _ (denseSeq V n) _).trans_lt (by linarith)⟩

end DiagonalAmalgam.Lattice
