module

public import Proofs.Slots

@[expose] public section

namespace DenseSpectrum

open SemidirectProduct

noncomputable section

def rotate : Z →* MulAut (Slot → D) where
  toFun z := {
    toFun f i := f (i + z.toAdd)
    invFun f i := f (i - z.toAdd)
    left_inv f := by funext i;simp
    right_inv f := by funext i;simp
    map_mul' f g := rfl
  }
  map_one' := MulEquiv.ext (fun f => by funext i;simp)
  map_mul' a b := MulEquiv.ext (fun f => by funext i; simp [add_assoc])

abbrev Wreath := (Slot → D) ⋊[rotate] Z
def array : Wreath := inl row
def turn : Wreath := inr T

def compressed : Subgroup Wreath := Subgroup.closure {array,turn}

theorem two_gen : ∃ a b : compressed, Subgroup.closure ({a,b} : Set compressed) = ⊤ := by
  let a : compressed := ⟨array,Subgroup.subset_closure (by simp)⟩
  let b : compressed := ⟨turn,Subgroup.subset_closure (by simp)⟩
  refine ⟨a,b,?_⟩
  rw [← Subgroup.map_subtype_inj,Subgroup.map_top,Subgroup.range_subtype,MonoidHom.map_closure]
  rw [Set.image_insert_eq,Set.image_singleton];rfl

theorem fg_compressed : Group.FG compressed := by
  obtain ⟨x,y,h⟩ := two_gen
  exact Group.fg_iff.mpr ⟨_,h,by simp⟩

theorem shifts (i : Slot) : (inl (fun j => row (j+i)) : Wreath) ∈ compressed := by
  let z : Z := Multiplicative.ofAdd i.val
  have ht : (inr z : Wreath) ∈ compressed := by
    have hh : turn ∈ compressed := Subgroup.subset_closure (by simp)
    have he : T ^ i.val = z := by apply Multiplicative.toAdd.injective;simp [T,z]
    rw [← he,map_pow]
    exact compressed.pow_mem hh _
  have hx : array ∈ compressed := Subgroup.subset_closure (by simp)
  have he : (inr z * array * (inr z)⁻¹ : Wreath) = inl (fun j => row (j+i)) := by
    apply SemidirectProduct.ext
    · simp [array]
      funext j
      change row (j + (i.val:ℤ)) = _
      simp
    · simp [array]
  rw [← he]
  exact compressed.mul_mem (compressed.mul_mem ht hx) (compressed.inv_mem ht)

def place (b : Bool) : Base →* Wreath := inl.comp (MonoidHom.pi (sheet b))

theorem place_mem (b : Bool) (x : Base) : place b x ∈ compressed := by
  have hx : x ∈ Subgroup.closure ({lamp,step} : Set Base) := by rw [generate_base];trivial
  induction hx using Subgroup.closure_induction with
  | one => rw [map_one];exact compressed.one_mem
  | mul _ _ _ _ hx hy => rw [map_mul];exact compressed.mul_mem hx hy
  | inv _ _ hx => rw [map_inv];exact compressed.inv_mem hx
  | mem x hx =>
    change (inl (fun i => sheet b i x) : Wreath) ∈ compressed
    rcases (show x = lamp ∨ x = step by simpa using hx) with rfl|rfl
    · simp_rw [sheet_lamp];exact shifts _
    · simp_rw [sheet_step];exact shifts _

def j (b : Bool) : Base →* compressed := (place b).codRestrict compressed (place_mem b)

theorem agree_marker (n : ℕ) : j false (marker n) = j true (marker n) := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    change sheet false i (marker n) = sheet true i (marker n)
    by_cases h : i = 0
    · subst i
      simpa [sheet,direction,coordinate,copy] using agree _ (marker_mem n)
    · simp [sheet,coord_marker _ _ h n]
  · rfl

end
end DenseSpectrum
