module

public import Proofs.Frequencies

@[expose] public section

namespace ZeroSeminorm.Digits

open scoped commutatorElement
open SemidirectProduct Multiplicative

variable {L : Type} [Group L]

def radix (i : Bool) : ℕ := if i then 13 else 11

theorem radix_ge (i : Bool) : (8 : ℤ) ≤ radix i := by cases i <;> decide

theorem radix_ok (i : Bool) : (5 : ℤ) ≤ radix i := le_trans (by decide) (radix_ge _)

theorem radix_coprime (i : Bool) : (radix i).Coprime (radix (!i)) := by cases i <;> decide

def symbol (z t : ℕ → L) (j : ℤ) (i : Bool) : L := letters (radix i) (radix_ok i) z t j

def joint (z t : ℕ → L) : Subgroup (Wreath (Bool → L)) :=
  Subgroup.closure {inr (ofAdd 1),inl (symbol z t)}

def place (i : Bool) : L →* (Bool → L) where
  toFun x k := if k=i then x else 1
  map_one' := by funext k;simp
  map_mul' x y := by funext k;by_cases h : k=i <;> simp [h]

theorem isolate (z t : ℕ → L) (n : ℕ) (i : Bool) :
    diagonal (Bool → L) (place i ⁅t n,z n⁆) ∈ joint z t := by
  let K := joint z t
  let f := symbol z t
  have hs : inr (ofAdd 1) ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : inl f ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨r,hr,hc⟩ := offset (radix_coprime i) n
  let v := ⁅f,shift (Bool → L) (ofAdd r) f⁆
  have hv : inl v ∈ K := by
    have h := translate hs hf r
    simp only [v,commutatorElement_def,map_mul,map_inv]
    exact K.mul_mem (K.mul_mem (K.mul_mem hf h) (K.inv_mem hf)) (K.inv_mem h)
  let m := (radix i:ℤ)^(n+1)
  have hm : 0 < m := pow_pos (by have := radix_ge i; omega) _
  have hp (j : ℤ) : v j = if j ≡ position (radix i) n [ZMOD m] then place i ⁅t n,z n⁆ else 1 := by
    funext k
    change ⁅letters (radix k) (radix_ok k) z t j,letters (radix k) (radix_ok k) z t (j-r)⁆ = _
    by_cases h : k=i
    · subst k
      rw [pulse_offset _ _ _ _ _ _ n hr]
      simp only [m,ite_apply,place,MonoidHom.coe_mk,OneHom.coe_mk,↓reduceIte,Pi.one_apply]
    have he : k = !i := by cases k <;> cases i <;> simp_all
    subst k
    rw [silent_offset _ (radix_ge _) _ _ _ _ hc]
    simp [ite_apply,place,commutatorElement_def]
  have he : block v m.toNat = fun _ => place i ⁅t n,z n⁆ := by
    funext j
    rw [block_eval hm hp j m.toNat (by omega),Int.toNat_of_nonneg hm.le,
      ite_eq_left (Int.emod_lt_of_pos _ hm)]
  change inl (fun _ => place i ⁅t n,z n⁆) ∈ K
  rw [← he]
  exact block_mem hs hv _

def both (L : Type) [Group L] : L →* Wreath (Bool → L) :=
  (diagonal (Bool → L)).comp { toFun := fun x _ => x, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem contains {z t : ℕ → L} (ht : Function.Surjective fun n => (z n,t n))
    (h : commutator L = ⊤) (x : L) : both L x ∈ joint z t := by
  have h₀ : commutator L ≤ (joint z t).comap (both L) := by
    rw [commutator_def,Subgroup.commutator_def,Subgroup.closure_le]
    rintro _ ⟨a,_,b,_,rfl⟩
    obtain ⟨n,hn⟩ := ht (b,a)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hn
    have h' : both L ⁅t n,z n⁆ =
        diagonal _ (place false ⁅t n,z n⁆) * diagonal _ (place true ⁅t n,z n⁆) := by
      rw [← map_mul]
      apply congrArg (diagonal (Bool → L))
      funext i
      cases i <;> simp [place,commutatorElement_def]
    change both L ⁅t n,z n⁆ ∈ joint z t
    rw [h']
    exact (joint z t).mul_mem (isolate _ _ _ _) (isolate _ _ _ _)
  exact h₀ (show x ∈ commutator L by rw [h];trivial)

def channel (i : Bool) : Wreath (Bool → L) →* Wreath L where
  toFun x := ⟨fun j => x.left j i,x.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem channel_mem {z t : ℕ → L} (i : Bool) (x : joint z t) :
    channel i x.val ∈ generated _ (radix_ok i) z t := by
  suffices joint z t ≤ (generated _ (radix_ok i) z t).comap (channel i) from this x.property
  apply (Subgroup.closure_le _).mpr
  rintro _ (rfl|h)
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · have hh := Set.mem_singleton_iff.mp h
    rw [hh]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

end ZeroSeminorm.Digits
