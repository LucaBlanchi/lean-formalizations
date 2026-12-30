module

public import Proofs.Single.Panel

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I : Type} [Group Q] [Field K] [Fintype Q] (P : Panel Q X I)

namespace Panel

def readMain (K : Type) [Field K] (P : Panel Q X I) (x : X) :=
  (Slice.cut K P.top).comp (rot K (P.place x)⁻¹)

theorem read_apply (x : X) (f : Q → K) :
    readMain K P x f = Slice.cut K P.top (rot K (P.place x)⁻¹ f) := rfl

variable [NeZero (Nat.card Q : K)]

theorem read_main (x y : X) (f : Q → K) (hf : f ∈ P.Cell K) :
    readMain K P x (rot K (P.place y) f) = if y=x then f else 0 := by
  obtain ⟨g,rfl⟩ := hf
  rw [read_apply,rot_rot]
  by_cases h : y = x
  · subst y; simp [Slice.cut_cut]
  simp only [h,↓reduceIte]
  exact clash_zero (P.main _ _ (Ne.symm h)) _

theorem read_aux (x : X) (j : Option I) (f : Q → K) (hf : f ∈ P.Bit K j) :
    readMain K P x f = 0 := by
  obtain ⟨g,rfl⟩ := hf
  rw [read_apply]
  cases j with
  | none => rw [aux,rot_fixed]; exact Slice.cut_in _ _ (fixed_mono le_top (fixed_mean _ _))
  | some i => exact clash_zero (P.mix x i) g

theorem aux_main (x : X) (j : Option I) (f : Q → K) (hf : f ∈ P.Cell K) :
    aux K P j (rot K (P.place x) f) = 0 := by
  obtain ⟨g,rfl⟩ := hf
  cases j with
  | none => rw [aux,mean_rot,kill_mean]
  | some i => simpa [aux] using clash_reverse (P.mix x i) g

variable [Fintype X] [Fintype I]

def assemble (m : X → Q → K) (l : Option I → Q → K) :=
  (∑ x, rot K (P.place x) (m x)) + ∑ i, l i

theorem extract (m : X → Q → K) (l : Option I → Q → K)
    (hm : ∀ x, m x ∈ P.Cell K) (hl : ∀ i, l i ∈ P.Bit K i) :
    (∀ x, readMain K P x (P.assemble m l) = m x) ∧
    (∀ i, aux K P i (P.assemble m l) = l i) := by
  constructor
  · intro x
    simp [assemble,map_sum,fun y => P.read_main x y _ (hm y),fun i => P.read_aux x i _ (hl i)]
  intro j
  have he (i : Option I) : aux K P j (l i) = if j=i then l i else 0 := by
    obtain ⟨g,hg⟩ := hl i
    rw [← hg,P.aux_aux]
  simp [assemble,map_sum,fun x => P.aux_main x j _ (hm x),he]
  cases j <;> simp

end Panel
end PadicBetti.Single
