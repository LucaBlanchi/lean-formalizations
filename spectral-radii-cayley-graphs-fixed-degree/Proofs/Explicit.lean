module
public import Proofs.Code
public import Proofs.Blocks
@[expose] public section
open Real Set List Function
namespace SpectralRadii
namespace Code
noncomputable section

/-- N is the first level, and the marker at level N+k has q k copies of ab. -/
structure Levels where
  N : ℕ
  q : ℕ → ℕ
  pos : ∀ k, 0 < q k
  bound : ∀ k, 8*q k ≤ N + k

namespace Levels
variable (L : Levels)

def width (k : ℕ) := L.N + k - 2*L.q k

def height (i : ℕ) := L.N + Blocks.row L.width i

def path (i : ℕ) :=
  word (L.q (Blocks.row L.width i)) (ofFn (Blocks.bits L.width i))

theorem path_chain (i) : (L.path i).IsChain (· ≠ ·) := chain _ _

theorem path_length (i) : (L.path i).length = L.height i := by
  simp only [path,word,height,length_append,marker_length,tail_length,length_ofFn]
  let k := Blocks.row L.width i
  change 2*L.q k + (L.N + k - 2*L.q k) = L.N + k
  have := L.bound (Blocks.row L.width i)
  change 8*L.q k ≤ L.N + k at this
  omega

theorem path_inj : Injective L.path := by
  intro i j h
  have he := (L.path_length i).symm.trans ((congrArg List.length h).trans (L.path_length j))
  have hr : Blocks.row L.width i = Blocks.row L.width j := Nat.add_left_cancel he
  apply Blocks.unique L.width hr
  apply injective_tail
  simp only [path,word] at h
  rw [congrArg L.q hr] at h
  exact List.append_cancel_left h

def element (i : ℕ) := ((L.path i).map generator).prod

theorem recover (i) : (L.element i emptyStack).val = L.path i := read_stack _ (L.path_chain i)

theorem injective : Injective L.element := by
  intro i j he
  apply L.path_inj
  rw [← L.recover i,← L.recover j,he]

theorem nontrivial (i) : L.element i ≠ 1 := by
  intro he
  have hh := L.path_length i
  rw [← L.recover i,he] at hh
  change 0 = L.N + Blocks.row L.width i at hh
  have := L.bound (Blocks.row L.width i)
  have := L.pos (Blocks.row L.width i)
  omega

theorem asymmetric (i j) : (L.element i)⁻¹ ≠ L.element j := by
  intro he
  let e := slots 0
  have hv : disp (motion e) ((L.path i).reverse.map e) = disp (motion e) ((L.path j).map e) := by
    rw [map_reverse,(marked_tree e).reverse,displacement,displacement]
    exact he
  have hc : (L.path i).reverse.IsChain (· ≠ ·) :=
    isChain_reverse.mpr ((L.path_chain i).imp fun _ _ h => Ne.symm h)
  have hw := (marked_tree e).unique _ _ (color_reduced _ _ hc)
    (color_reduced _ _ (L.path_chain j)) hv
  have ha : 0 < (ofFn (Blocks.bits L.width i)).length := by
    rw [length_ofFn]
    have := L.bound (Blocks.row L.width i)
    have := L.pos (Blocks.row L.width i)
    change 0 < L.N + Blocks.row L.width i - 2*L.q (Blocks.row L.width i)
    omega
  exact not_reverse (L.pos (Blocks.row L.width j)) ha (List.map_injective_iff.mpr e.injective hw)

def family (cyclic : Bool) {d : ℝ} (hd : 100*log d ≤ L.N) : Family (columns cyclic) d where
  v := L.element
  level := L.height
  words i j := (L.path i).map (slots (if cyclic then j else 0))
  distinct := L.injective
  nontrivial := L.nontrivial
  asymmetric := L.asymmetric
  large i := hd.trans (by unfold height; exact_mod_cast Nat.le_add_right _ _)
  length i _ := by rw [length_map,path_length]
  reduced i _ := color_reduced _ _ (L.path_chain i)
  represents _ _ := displacement _ _
  isolate i := by
    cases cyclic
    · exact isolated false _ (L.path_chain i)
    · exact isolated true _ (L.path_chain i)
  next i := by
    let k := Blocks.row L.width i
    have e : L.height i + 1 = L.N + (k+1) := Nat.add_assoc _ _ _
    refine ⟨L.q (k+1),by rw [e]; exact L.bound _,?_⟩
    rw [e]
    refine ⟨Blocks.encode L.width (k+1),Blocks.inj _ _,?_⟩
    intro z
    change Fin (L.width (k+1)) → Bool at z
    constructor
    · by_contra! h
      have hh := Blocks.monotone_row L.width h
      rw [Blocks.row_encode L.width (k+1) z] at hh
      exact Nat.not_succ_le_self k hh
    · unfold height
      rw [Blocks.row_encode L.width (k+1) z]

def selection (x : Bits) : Set Base := {v | ∃ i, x i = true ∧ L.element i = v}

end Levels
end
end Code

theorem explicit_interval (cyclic : Bool) (L : Code.Levels) {d c : ℝ} {B : ℝ → ℝ}
    (hd : 100000000 ≤ d) (hn : 100*log d ≤ L.N) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) :
    ∃ m, Minimum (counts ((columns cyclic).words L.selection)) d c B m ∧
      range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) :=
  variation hd (L.family cyclic hn) hc hb

end SpectralRadii
