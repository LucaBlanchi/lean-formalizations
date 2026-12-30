module
public import Proofs.Necessity.Linear

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

variable {V : Finset (ι → ℝ)}
def peak (V : Finset (ι → ℝ)) (x : ι → ℝ) (f : (ι → ℝ) →ₗ[ℝ] ℝ) :=
  V.filter fun z => f z = f x

omit [Fintype ι] in
theorem insert_bd (S : Set (ι → ℝ)) (y : ι → ℝ) : dim (insert y S) ≤ dim S + 1 := by
  unfold dim
  rw [direction_affineSpan ℝ (insert y S),direction_affineSpan ℝ S]
  exact finrank_vectorSpan_insert_le_set ℝ S y

omit [Fintype ι] in
theorem turn {g : (ι → ℝ) →ₗ[ℝ] ℝ} (lt : f y < f x) (hm : ∀ z ∈ V, f z ≤ f x)
    (gy : g y = g x) (eq : ∀ i ∈ V, f i = f x → g i = g x)
    (hz : z ∈ V) (hg : g x < g z) :
    ∃ k : (ι → ℝ) →ₗ[ℝ] ℝ, k y < k x ∧ (∀ z ∈ V, k z ≤ k x) ∧ peak V x f ⊂ peak V x k := by
  let a := fun t => (f x - f t) / (g t - g x)
  obtain ⟨t,ht,htmin⟩ := exists_min_image (V.filter (fun t => g x < g t)) a ⟨z,mem_filter.mpr ⟨hz,hg⟩⟩
  obtain ⟨hv,gt⟩ := mem_filter.mp ht
  have ft : f t ≠ f x := fun e => gt.ne' (eq t hv e)
  have pos : 0 < a t := div_pos (sub_pos.mpr ((hm t hv).lt_of_ne ft)) (sub_pos.mpr gt)
  let k := f + a t • g
  have form (u) : k u = f u + a t * g u := by simp [k]
  refine ⟨k,?_,?_,ssubset_def.mpr ⟨?_,?_⟩⟩
  · rw [form,form,gy]
    exact add_lt_add_left lt _
  · intro u hu
    rw [form,form]
    rcases lt_or_ge (g x) (g u) with p|p
    · have h := (le_div_iff₀ (sub_pos.mpr p)).mp (htmin u (mem_filter.mpr ⟨hu,p⟩))
      linarith only [h]
    exact add_le_add (hm u hu) (mul_le_mul_of_nonneg_left p pos.le)
  · unfold peak
    intro u hu
    obtain ⟨hu,e⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu, by rw [form,form,e,eq u hu e]⟩
  · intro h
    have e : k t = k x := by
      rw [form,form]
      have h' : a t * (g t-g x) = f x-f t := div_mul_cancel₀ _ (sub_pos.mpr gt).ne'
      linarith only [h']
    unfold peak at h
    exact ft (mem_filter.mp (h (mem_filter.mpr ⟨hv,e⟩))).2

theorem tilt (hx : x ∈ S) (hp : x ∈ P) (y : ι → ℝ) (low : dim S + 1 < dim P) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, g y = g x ∧ (∀ i ∈ S, g i = g x) ∧ ∃ z ∈ P, g x < g z := by
  have bd := insert_bd S y
  obtain ⟨g,eq,z,hz,hg⟩ := separate (x:=x) (S:=insert y S) (Set.mem_insert_of_mem y hx) hp (lt_of_le_of_lt bd low)
  exact ⟨g,eq y (Set.mem_insert y S),fun i hi => eq i (Set.mem_insert_of_mem y hi),z,hz,hg⟩

omit [Fintype ι] in
theorem pack (_hx : x ∈ V) (x' : ι → ℝ) (e : x' ∈ V) (eq : f x' = f x) :
    x' ∈ (peak V x f : Set (ι → ℝ)) := by
  exact mem_filter.mpr ⟨e,eq⟩

theorem perturb (hx : x ∈ V) (_hy : y ∈ V) (lt : f y < f x) (hm : ∀ z ∈ V, f z ≤ f x)
    (low : dim (peak V x f : Set (ι → ℝ)) + 1 < dim (V:Set (ι → ℝ))) :
    ∃ k : (ι → ℝ) →ₗ[ℝ] ℝ, k y < k x ∧ (∀ z ∈ V, k z ≤ k x) ∧ peak V x f ⊂ peak V x k := by
  have hx' := pack (f:=f) hx x hx rfl
  have t := tilt (P:=(V:Set (ι → ℝ))) hx' hx y low
  obtain ⟨g,e,eq,z,hz,hg⟩ := t
  have e' (i) (hi : i ∈ V) (he : f i = f x) : g i = g x := by
    exact eq i (pack hx i hi he)
  exact turn (g:=g) (z:=z) lt hm e e' hz hg

end EhrhartCaps.Nec
