module
public import Proofs.Homogenize
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

abbrev Seq := ℤ → ℝ
def test : Set (Seq →ₗ[ℝ] ℝ) := range (fun i : ℤ => LinearMap.proj i)
def Small (f : Seq) : Prop := f ∈ finitePart test
theorem small_iff {f : Seq} : Small f ↔ ∃ b, ∀ i, |f i| ≤ b := by
  constructor
  · rintro ⟨b,hb⟩;exact ⟨b,fun i => hb _ (mem_range_self i)⟩
  · rintro ⟨b,hb⟩;refine ⟨b,?_⟩;rintro _ ⟨i,rfl⟩;exact hb i

structure Mean (μ : Seq →ₗ[ℝ] ℝ) : Prop where
  bound : ∀ f b, (∀ i, |f i| ≤ b) → |μ f| ≤ b
  fixed : ∀ b, μ (fun _ => b) = b
  shift : ∀ f, Small f → ∀ n : ℤ, μ (fun i => f (i+n)) = μ f

theorem exists_mean : ∃ μ, Mean μ := by
  let A : (ℝ × finitePart test) →ₗ[ℝ] Seq :=
    { toFun := fun p i => p.1 + (p.2.val (i+1)-p.2.val i)
      map_add' := by intro x y;funext i;simp;ring
      map_smul' := by intro a x;funext i;simp;ring }
  let P := LinearMap.fst ℝ ℝ (finitePart test)
  have bound (p : ℝ × finitePart test) (b : ℝ) (h : ∀ f ∈ test, |f (A p)| ≤ b) :
      |P p| ≤ b := by
    let f := p.2.val
    have H (i : ℤ) : |p.1+(f (i+1)-f i)| ≤ b := h _ (mem_range_self i)
    obtain ⟨c,hc⟩ := small_iff.mp (show Small f from p.2.property)
    have bd : BddAbove (range f) := ⟨c,by rintro _ ⟨i,rfl⟩;exact (le_abs_self _).trans (hc i)⟩
    have hi (i : ℤ) : f i ≤ sSup (range f) := le_csSup bd (mem_range_self _)
    have h1 : sSup (range f) ≤ p.1 + sSup (range f) + b := by
      apply csSup_le (range_nonempty f)
      rintro _ ⟨i,rfl⟩
      linarith [(abs_le.mp (H i)).1,hi (i+1)]
    have h2 : sSup (range f) ≤ b - p.1 + sSup (range f) := by
      apply csSup_le (range_nonempty f)
      rintro _ ⟨i,rfl⟩
      have hh := (abs_le.mp (H (i-1))).2
      rw [sub_add_cancel] at hh
      linarith [hi (i-1)]
    change |p.1| ≤ b
    rw [abs_le];constructor <;> linarith
  obtain ⟨μ,he,hb⟩ := extend (S:=test) (range_nonempty _) A P bound
  have fixed (b : ℝ) : μ (fun _ => b) = b := by simpa [A,P] using he (b,0)
  refine ⟨μ,⟨?_,fixed,?_⟩⟩
  · intro f b h
    apply hb
    rintro _ ⟨i,rfl⟩;exact h i
  · intro f hf
    let F (n : ℤ) : Seq := fun i => f (i+n)
    have step (n : ℤ) : μ (F (n+1)) = μ (F n) := by
      have h : Small (F n) := by
        obtain ⟨b,hb'⟩ := small_iff.mp hf
        exact small_iff.mpr ⟨b, fun i => hb' _⟩
      have e : A (0,⟨_,h⟩) = F (n+1) - F n := by
        funext i
        change 0+(f (i+1+n)-f (i+n))=f (i+(n+1))-f (i+n)
        rw [zero_add,show i+1+n=i+(n+1) by omega]
      have h0 := he (0,⟨_,h⟩)
      rw [e,map_sub] at h0
      exact sub_eq_zero.mp h0
    intro n
    change μ (F n) = μ f
    induction n using Int.induction_on with
    | zero => simp [F]
    | succ k ih => exact (step _).trans ih
    | pred k ih =>
      rw [← step,sub_add_cancel];exact ih

end DiagonalAmalgam.Two
end
