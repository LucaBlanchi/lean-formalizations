module

public import Proofs.Degree
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Set Polynomial Filter
open scoped Topology
variable {d D : ℕ} {p : ℕ → ℕ}

theorem realize_high {m : ℕ → ℕ} (hd : 2 ≤ d) (hp : ∀ i < d, 0 < p i)
    (hD : 0 < D) (hm : ∀ i < d, 0 < m i) (hmD : ∀ i < d, m i ∣ D)
    (hc : ∀ i < d, ∀ t ≤ i, m i ∣ m t) (ht : m d = 1)
    (hpm : ∀ i < d, p i ∣ m i) (hpe : p (d-1) = m (d-1)) (s : Bool) :
    ∃ P : Set (Fin d → ℝ), Polytope P D ∧ 0 ∈ interior P ∧ Indices m P ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let F (t : ℕ) := unitTerm t (p t)
  have hu : ∀ t < d, Bundle i D m (F t) (· = t) := fun t h =>
    Bundle.term (by simpa) (hp t h) (by simpa) (hm t h) (hmD t h) (hc t h) (hpm t h)
      (by intro h';rw [Fintype.card_fin] at h';rw [show t = d-1 by omega];exact hpe)
  have ha : Bundle i D m (∑ t ∈ Finset.range d, F t) (· < Fintype.card (Fin d)) := by
    rw [Fintype.card_fin];exact Bundle.sum d hu
  obtain ⟨P,hP,h0,hi,hs,Q,hE⟩ := ha.realize
    (j:=j) (show i ≠ j by simp [i,j]) (by simpa) s
  have he (n : ℕ) : L P n = Q.eval (n:ℚ) - ((if s then 2 else 1:ℕ):ℚ) *
      ∑ t ∈ Finset.range d, (n:ℚ)^t * Int.fract ((n:ℚ)/(p t)) := by
    have hh := hE n
    rw [←hh]
    have hc : (∑ t ∈ Finset.range d, F t) n = -∑ t ∈ Finset.range d, (n:ℚ)^t * Int.fract ((n:ℚ)/(p t)) := by
      rw [Finset.sum_apply,← Finset.sum_neg_distrib]
      rfl
    cases s <;> simp only [Pi.sub_apply,Pi.add_apply,Bool.false_eq_true,ite_false,ite_true,hc]
    all_goals push_cast;ring
  refine ⟨P,hP,h0,hi,hs,Q,count_degree hP (interior_subset h0) hD ?_,he⟩
  intro n
  rw [he,Finset.sum_eq_zero,mul_zero,sub_zero]
  intro t ht
  have hdiv : p t ∣ D*n := dvd_mul_of_dvd_left ((hpm t (Finset.mem_range.mp ht)).trans (hmD t (Finset.mem_range.mp ht))) n
  obtain ⟨k,hk⟩ := hdiv
  have heq : (p t:ℚ) ≠ 0 := by exact_mod_cast (hp t (Finset.mem_range.mp ht)).ne'
  rw [hk,Nat.cast_mul,mul_div_cancel_left₀ _ heq,Int.fract_natCast,mul_zero]

theorem line_count {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (n : ℕ) :
    L (box (Fin 1) (-l) r) n = (⌊(n:ℝ)*r⌋ : ℚ) + 1 + (⌊(n:ℝ)*l⌋ : ℚ) := by
  have he : points (box (Fin 1) (-l) r) n = lattice (box (Fin 1) (-(n*l)) (n*r)) := by
    ext x
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨y,hy,rfl⟩ i
      simpa using And.intro (mul_le_mul_of_nonneg_left (hy i).1 (Nat.cast_nonneg (α:=ℝ) n))
        (mul_le_mul_of_nonneg_left (hy i).2 (Nat.cast_nonneg (α:=ℝ) n))
    · intro hx
      by_cases hn : n=0
      · subst n
        refine ⟨0,fun _ => ⟨neg_nonpos.mpr hl,hr⟩,?_⟩
        ext i
        simpa using (show (0:ℝ) = x i by simpa [← le_antisymm_iff] using hx i)
      have h : (0:ℝ)<n := by positivity
      refine ⟨fun i => x i/(n:ℝ),fun i => ?_,by ext; exact mul_div_cancel₀ _ h.ne'⟩
      rw [le_div_iff₀' h,div_le_iff₀' h,mul_neg]
      exact hx i
  have e : 0 ≤ ⌊(n:ℝ)*r⌋+1- -⌊(n:ℝ)*l⌋ := by
    have := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hr)
    have := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hl)
    omega
  rw [L,he,lattice_box_floor,(box_count _ _).2,Fintype.card_fin,pow_one,
    ←Int.cast_natCast,Int.toNat_of_nonneg e]
  push_cast;ring

theorem line_indices {m : ℕ → ℕ} (hm : m 1 = 1)
    (h : 0 < m 0) {l : ℝ} (hl : 0 ≤ l)
    (hp : Polytope (box (Fin 1) (-l) (1/m 0)) (m 0)) :
    Indices m (box (Fin 1) (-l) (1/m 0)) := by
  let r : ℝ := 1/m 0
  let x : Fin 1 → ℝ := fun _ => r
  have hr : 0 < r := by unfold r; positivity
  have hx : Face (box (Fin 1) (-l) r) {x} := by
    refine ⟨singleton_nonempty _,convex_singleton _,singleton_subset_iff.mpr
      (fun _ => ⟨by linarith,le_rfl⟩),?_⟩
    rintro u hu v hv z hz ⟨a,b,ha,hb,e,rfl⟩
    apply mem_singleton_iff.mpr
    ext i
    have eq := congrFun (mem_singleton_iff.mp hz) i
    change a*u i + b*v i = r at eq
    apply le_antisymm (hu i).2
    by_contra! h'
    have h'' : u i < r := h'
    linarith [mul_lt_mul_of_pos_left h'' ha,mul_le_mul_of_nonneg_left (hv i).2 hb.le,
      congrArg (· * r) e]
  intro j hj n _
  rw [Fintype.card_fin] at hj
  interval_cases j
  · constructor
    · intro he
      obtain ⟨y,hy,hg⟩ := he _ hx (by simp [dim])
      have ey : y = x := by
        refine affineSpan_induction (p:=fun y => y = x) hy (fun _ h => h) ?_
        rintro c u v w rfl rfl rfl
        simp
      obtain ⟨t,ht⟩ := hg 0
      subst y
      change (n:ℝ)*(1/(m 0:ℝ)) = t at ht
      rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_comm] at ht
      have hd : (m 0:ℤ) ∣ (n:ℤ) := ⟨t,by exact_mod_cast ht⟩
      exact_mod_cast hd
    · intro hd F hF _
      obtain ⟨y,hy⟩ := hF.1
      obtain ⟨z,hz,hg⟩ := hF.hits_grid hp.convex Subset.rfl hp (hF.2.2.subset hy) hy hd
      exact grid_meets hz hg
  · rw [hm,iff_true_intro (one_dvd n),iff_true]
    intro F hF he
    have hh : (affineSpan ℝ F).direction = ⊤ := Submodule.eq_top_of_finrank_eq (by
      change dim F = _;simp [he])
    obtain ⟨z,hz⟩ := hF.1
    refine ⟨0,?_,by simpa using Grid.zero⟩
    have h : -z ∈ (affineSpan ℝ F).direction := by rw [hh];trivial
    simpa using (affineSpan ℝ F).vadd_mem_of_mem_direction h (subset_affineSpan ℝ F hz)

theorem realize_line {m : ℕ → ℕ} (hp : 0 < p 0) (hm : p 0 = m 0) (hm' : m 1 = 1)
    (hq : p 0 ∣ D) (s : Bool) :
    ∃ P : Set (Fin 1 → ℝ), Polytope P D ∧ (interior P).Nonempty ∧ Indices m P ∧
      (s = true → ∀ x ∈ P, -x ∈ P) ∧ Formula p P (if s then 2 else 1) := by
  let r : ℝ := 1/p 0
  let l := if s then r else 0
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 ≤ l := by cases s <;> simp [l,hr.le]
  have hbox (D : ℕ) (hq : p 0 ∣ D) : Polytope (box (Fin 1) (-l) r) D := by
    have eq : box (Fin 1) (-l) r = convexHull ℝ ((univ : Set (Fin 1)).pi (fun _ => {-l,r})) := by
      rw [convexHull_pi]
      ext x
      simp [box,convexHull_pair,segment_eq_Icc (show -l ≤ r by linarith),Pi.le_def,forall_and]
    rw [eq]
    apply Polytope.of_set
    · exact (Finite.pi' (fun _ => (finite_singleton r).insert (-l))).subset
        (fun x hx i => hx i (mem_univ i))
    · intro x hx i
      obtain ⟨t,ht⟩ := hq
      have hh : (D:ℝ)*r = ↑(t:ℤ) := by rw [ht];simp [r,hp.ne',mul_comm]
      rw [Pi.smul_apply,smul_eq_mul]
      rcases hx i (mem_univ i) with h|h
      · rw [h,mul_neg]
        cases s
        · exact ⟨0,by simp [l]⟩
        · exact ⟨-t,by simp [l,hh]⟩
      · exact ⟨t,by rw [show x i = r from h,hh]⟩
  refine ⟨box _ (-l) r,hbox D hq,⟨fun _ => r/2,?_⟩,?_,?_,?_⟩
  · rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ x : Fin 1 → ℝ in 𝓝 (fun _ => r/2), ∀ i, -l ≤ x i ∧ x i ≤ r
    apply eventually_all.mpr
    intro i
    have he : ContinuousAt (fun x : Fin 1 → ℝ => x i) (fun _ => r/2) :=
      (continuous_apply i).continuousAt
    filter_upwards [he.eventually (p:=fun y => -l<y ∧ y<r)
      ((lt_mem_nhds (by dsimp;linarith)).and (gt_mem_nhds (by dsimp;linarith)))] with x hx
    exact ⟨hx.1.le,hx.2.le⟩
  · unfold r;rw [hm];exact line_indices hm' (hm ▸ hp) hl (by rw [←hm];exact hbox _ dvd_rfl)
  · rintro rfl x hx i
    simpa [l] using And.intro (neg_le_neg (hx i).2) (neg_le_neg (hx i).1)
  · let m : ℕ := if s then 2 else 1
    refine ⟨C ((m:ℚ)/p 0)*X+1,natDegree_add_le _ _ |>.trans
      (max_le (by exact natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X,zero_add,le_refl]))
        (by simp)),fun n => ?_⟩
    rw [line_count hl hr.le]
    have e : ⌊(n:ℝ)*r⌋ = ⌊(n:ℚ)/p 0⌋ := by
      simp [r,←div_eq_mul_inv,Int.floor_div_natCast]
    cases s <;> simp [l,m,e,Int.fract,-Int.self_sub_floor,div_eq_mul_inv] <;> ring
end EhrhartCaps
