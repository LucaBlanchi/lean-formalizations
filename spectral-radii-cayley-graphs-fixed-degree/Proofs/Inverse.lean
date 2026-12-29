module
public import Proofs.Cantor
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Tactic.Linarith
@[expose] public section
open Set
namespace SpectralRadii

/-- A parameter-dependent equation in a compact domain with unique solutions. -/
theorem continuous_root {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace X] [CompactSpace T] [T2Space X]
    (F : X → T → ℝ) (hc : Continuous (fun p : X × T => F p.1 p.2))
    (r : X → T) (hr : ∀ x t, F x t = 0 ↔ r x = t) :
    Continuous r := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hc' : IsClosed {p : X × T | F p.1 p.2 = 0} :=
    isClosed_eq hc continuous_const
  have eq : r ⁻¹' s = Prod.fst '' ({p : X × T | F p.1 p.2 = 0} ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro h
      exact ⟨(x, r x), ⟨(hr x _).mpr rfl, h⟩, rfl⟩
    · rintro ⟨⟨y,t⟩,⟨ht,h⟩,rfl⟩
      change r y ∈ s
      rw [(hr y t).mp ht]
      exact h
  rw [eq]
  exact continuous_fst.isClosedMap _ (hc'.inter (hs.preimage continuous_snd))

variable {W : Type*} [TopologicalSpace W] [CompactSpace W]
  {f : (ℕ → Bool) → W → ℝ}

theorem continuous_min (hf : Continuous (fun p : (ℕ → Bool) × W => f p.1 p.2))
    (m : (ℕ → Bool) → ℝ)
    (att : ∀ x, ∃ w, f x w = m x)
    (lb : ∀ x w, m x ≤ f x w) : Continuous m := by
  have eq : m = fun x => sInf (f x '' univ) := by
    funext x
    symm; apply IsLeast.csInf_eq
    obtain ⟨w,hw⟩ := att x
    exact ⟨⟨w,mem_univ _,hw⟩,by rintro _ ⟨v,_,rfl⟩; exact lb x v⟩
  rw [eq]
  exact isCompact_univ.continuous_sInf (f := f) hf

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [LinearOrder T]
  [T2Space W]

/-- Comparison of return series, evaluated only at the first inverse argument,
passes through inversion and through the minimum over the auxiliary parameter. -/
theorem inverse_interpolation
    (G : (ℕ → Bool) → T → ℝ)
    (hc : Continuous (fun p : (ℕ → Bool) × T => G p.1 p.2))
    (inc : ∀ x, StrictMono (G x))
    (w : W → ℝ) (hw : Continuous w)
    (r : (ℕ → Bool) → W → T)
    (root : ∀ x v, G x (r x v) = w v)
    (obj : W → T → ℝ)
    (hobj : Continuous (fun p : W × T => obj p.1 p.2))
    (dec : ∀ v, StrictAnti (obj v))
    (m : (ℕ → Bool) → ℝ)
    (att : ∀ x, ∃ v, obj v (r x v) = m x)
    (lb : ∀ x v, m x ≤ obj v (r x v))
    (mono : ∀ x y, x ≤ y → ∀ t, G x t ≤ G y t)
    (over : ∀ n u t, G (cut (n+1) (Function.update u n true) false) t ≤
      G (cut (n+1) (Function.update u n false) true) t)
    (strict : ∀ t, G (fun _ => false) t < G (fun _ => true) t) :
    range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) := by
  have cr : Continuous (fun p : (ℕ → Bool) × W => r p.1 p.2) := by
    apply continuous_root (fun p t => G p.1 t - w p.2)
    · exact (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
        (hw.comp (continuous_snd.comp continuous_fst))
    · intro p t
      rw [sub_eq_zero, ← root p.1 p.2, (inc _).injective.eq_iff, eq_comm]
  have cm : Continuous m := continuous_min (f := fun x v => obj v (r x v))
    (hobj.comp (continuous_snd.prodMk cr)) m att lb
  have compare (x y : ℕ → Bool) (h : ∀ t, G x t ≤ G y t) : m x ≤ m y := by
    obtain ⟨v,hv⟩ := att y
    rw [← hv]
    apply (lb x v).trans
    apply (dec v).antitone
    apply (inc y).le_iff_le.mp
    rw [root, ← root x v]
    exact h _
  refine ⟨fill m cm (fun x y h => compare x y (mono x y h)) (fun n u => compare _ _ (over n u)), ?_⟩
  obtain ⟨v,hv⟩ := att (fun _ => true)
  rw [← hv]
  apply lt_of_le_of_lt (lb _ v)
  apply dec v
  apply (inc (fun _ => true)).lt_iff_lt.mp
  rw [root, ← root (fun _ => false) v]
  exact strict _
end SpectralRadii
