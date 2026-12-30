module

public import Proofs.Forms

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

namespace G

def horizontal (H : Subgroup (G C a)) : Submodule (ZMod p) K where
  carrier := {x | ∃ v, inc C a v ∈ H ∧ C.top v = x}
  zero_mem' := ⟨0,by rw [inc_zero]; exact H.one_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [← inc_mul]; exact H.mul_mem hx hy,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    refine ⟨c.val • x,by rw [← inc_pow]; exact H.pow_mem hx _,?_⟩
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

lemma full_horizontal (H : Subgroup (G C a)) : horizontal H = ⊤ ↔ G.V C a ≤ H := by
  constructor
  · intro h
    have hz (x : K) : z C a x ∈ H := by
      obtain ⟨v,hv,rfl⟩ := (show x ∈ horizontal H by rw [h]; trivial)
      rw [← inc_p]
      exact H.pow_mem hv _
    intro x hx
    rw [eq_inc (memV.mp hx)]
    obtain ⟨y,hy,he⟩ := (show C.top x.v ∈ horizontal H by rw [h]; trivial)
    obtain ⟨u,hu⟩ := (C.exactness (x.v-y)).mp (by rw [map_sub,he,sub_self])
    have ht := H.mul_mem (hz u) hy
    rwa [z,inc_mul,hu,sub_add_cancel] at ht
  · intro h
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := C.onto x
    exact ⟨v,h rfl,rfl⟩

lemma form_of_pivot {H : Subgroup (G C a)} (y : G C a) (hy : y ∈ H)
    (x : C.V) (hx : pivot C a x ∈ H) :
    ∃ (u : C.V) (k : ℕ), inc C a u ∈ H ∧ y = form C a u x k := by
  let k := y.t.val
  let w := y * (pivot C a x ^ k)⁻¹
  have ht : w.t = 0 := by
    unfold w k
    simp [nsmul_eq_mul]; exact add_neg_cancel _
  have hw : w ∈ H := H.mul_mem hy (H.inv_mem (H.pow_mem hx k))
  exact ⟨w.v,k,(eq_inc ht) ▸ hw,(mul_inv_eq_iff_eq_mul.mp (eq_inc ht))⟩

lemma choose_pivot (H : Subgroup (G C a)) (h : ¬ H ≤ G.V C a) :
    ∃ x, pivot C a x ∈ H := by
  obtain ⟨y,hy,hv⟩ := Set.not_subset.mp h
  have ht : y.t ≠ 0 := hv
  let k := y.t⁻¹.val
  have he : (y^k).t = 1 := by rw [t_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,inv_mul_cancel₀ ht]
  refine ⟨(y^k).v,?_⟩
  rw [show pivot C a (y^k).v = y^k from G.ext rfl he.symm]
  exact H.pow_mem hy k

lemma proper_full {H : Subgroup (G C a)} (hne : H ≠ ⊤) (hh : horizontal H = ⊤) :
    H = G.V C a := by
  have h := (full_horizontal H).mp hh
  refine le_antisymm ?_ h
  by_contra hn
  obtain ⟨x,hx⟩ := choose_pivot H hn
  apply hne
  apply top_unique
  intro y _
  obtain ⟨u,k,_,rfl⟩ := form_of_pivot y (Subgroup.mem_top _) x (Subgroup.mem_top _)
  exact H.mul_mem (h rfl) (H.pow_mem hx k)

lemma normal_forms (H : Subgroup (G C a)) :
    ∃ x : C.V, ∀ y ∈ H, ∃ (u : C.V) (k : ℕ), C.top u ∈ horizontal H ∧ y = form C a u x k := by
  by_cases h : H ≤ G.V C a
  · refine ⟨0,fun y hy => ⟨y.v,0,⟨y.v,?_,rfl⟩,?_⟩⟩
    · exact (eq_inc (memV.mp (h hy))) ▸ hy
    · simpa only [form,pow_zero,mul_one] using eq_inc (memV.mp (h hy))
  obtain ⟨x,hx⟩ := choose_pivot H h
  refine ⟨x,fun y hy => ?_⟩
  obtain ⟨u,k,hu,he⟩ := form_of_pivot y hy x hx
  exact ⟨u,k,⟨_,hu,rfl⟩,he⟩

lemma horizontal_z : horizontal (Z C a) = ⊥ := by
  apply bot_unique
  rintro _ ⟨u,hu,rfl⟩
  exact (memZ.mp hu).2

lemma horizontal_bot : horizontal (⊥ : Subgroup (G C a)) = ⊥ := by
  apply bot_unique
  rintro _ ⟨u,hu,rfl⟩
  rw [inc_inj ((Subgroup.mem_bot.mp hu).trans inc_zero.symm),map_zero]
  exact Submodule.zero_mem _

end G
end TwoProfiles.Siblings
