module
public import Proofs.Explicit
@[expose] public section
open Real Set Function
namespace SpectralRadii

theorem Blocks.record (L : ℕ → ℕ) {k : ℕ} (u : Fin (L k) → Bool) :
    List.ofFn (bits L (encode L k u)) = List.ofFn u := by
  have aux (i j) (b : Fin (L i) → Bool) (c : Fin (L j) → Bool)
      (e : i = j) (he : encode L i b = encode L j c) : List.ofFn b = List.ofFn c := by
    subst j
    rw [inj L _ he]
  exact aux _ _ _ _ (row_encode L k u) (recover L _)

def catalogue {P : Type} [Group P] (L : Code.Levels) (r : Color → P) : Set P :=
  {v | ∃ k, ∃ b : Fin (L.N + k - 2*L.q k) → Bool,
    ((Code.word (L.q k) (List.ofFn b)).map r).prod = v}

theorem catalogue_range (L : Code.Levels) : range L.element = catalogue L generator := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Blocks.row L.width i,Blocks.bits L.width i,rfl⟩
  · rintro ⟨k,b,rfl⟩
    change Fin (L.width k) → Bool at b
    refine ⟨Blocks.encode L.width k b,?_⟩
    unfold Code.Levels.element Code.Levels.path
    rw [Blocks.record L.width b,Blocks.row_encode L.width k b]
    rfl

attribute [local instance] SpectralRadii.letterCount in
/-- The two concrete markings are specified by their actions on the 65 labels.
For the ordinary case only the six named labels are used. -/
def layout {P : Type} [Group P] (cyclic : Bool) (C : Columns P) (r : Color → P) : Prop :=
  Injective r ∧ (∀ i, r i ≠ 1) ∧ C.allowed = (if cyclic then Set.univ else insert 32 (range place)) ∧
  ∀ j, let k := if cyclic then j else (0 : Letter)
       C.u j = 32-k ∧ (∀ i, C.s j (place i - k) = r i) ∧
       ∀ z, (∀ i, place i - k ≠ z) → C.s j z = 1

theorem layout_realized (cyclic : Bool) : layout cyclic (columns cyclic) generator := by
  have hi : Injective generator := by
    intro i j h
    have e : [i] = [j] := by
      rw [← read_stack [i] (by simp),← read_stack [j] (by simp)]
      simp [h]
    simpa using e
  refine ⟨hi,generator_ne,rfl,?_⟩
  intro j
  let k := if cyclic then j else (0 : Letter)
  refine ⟨rfl,fun i => moving (slots k) i,?_⟩
  intro z hz
  have h : z ∉ range (slots k) := by
    rintro ⟨i,e⟩
    exact hz i e
  change motion (slots k) z = 1
  simp [motion,h]

def chooseEdges {P : Type} (v : ℕ → P) (x : Bits) : Set P :=
  {g | ∃ i, x i = true ∧ v i = g}

/-- Both the six-letter and the cyclic 65-letter return series give a
nondegenerate interval under the inverse-and-minimum operation. The level
parameters need satisfy only the stated integer bounds. -/
theorem realizations (cyclic : Bool) (L : Code.Levels) {d c : ℝ} {B : ℝ → ℝ}
    (hd : 100000000 ≤ d) (hn : 100*log d ≤ L.N) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) :
    ∃ (P : Type) (_ : Group P) (C : Columns P) (r : Color → P) (v : ℕ → P),
      layout cyclic C r ∧ Injective v ∧ range v = catalogue L r ∧
      ∃ m, Minimum (counts (C.words (chooseEdges v))) d c B m ∧
        range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
        m (fun _ => false) < m (fun _ => true) :=
  ⟨Base,inferInstance,columns cyclic,generator,L.element,layout_realized cyclic,
    L.injective,catalogue_range L,explicit_interval cyclic L hd hn hc hb⟩

end SpectralRadii
