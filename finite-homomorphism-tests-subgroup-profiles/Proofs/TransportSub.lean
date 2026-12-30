module

public import Proofs.Horizontal

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

namespace Transport
variable (d : Transport C a b W V) (H : Subgroup (G C a)) (h : horizontal H = W)

include h in
lemma send_mul {x y : G C a} (hx : x ∈ H) (hy : y ∈ H) :
    d.send (x*y) = d.send x * d.send y := by
  obtain ⟨r,hr⟩ := normal_forms H
  obtain ⟨u,k,hu,rfl⟩ := hr x hx
  obtain ⟨v,l,hv,rfl⟩ := hr y hy
  rw [h] at hu hv
  rw [d.send_form _ _ hu,d.send_form _ _ hv,form_mul,form_mul,d.send_form]
  · rw [map_add,map_add,d.soc,d.top,map_smul,d.intertwine _ hv]
  rw [map_add,map_add,C.ts,add_zero]
  exact W.add_mem hu hv

def hom (h : horizontal H = W) : H →* G C b where
  toFun x := d.send x.val
  map_mul' x y := d.send_mul H h x.property y.property
  map_one' := by
    change d.send 1 = 1
    rw [← inc_zero,d.send_inc,map_zero,inc_zero]

def mapped (h : horizontal H = W) := (d.hom H h).range

lemma send_mem (h : horizontal H = W) (x : G C a) : d.send x ∈ d.mapped H h ↔ x ∈ H := by
  constructor
  · rintro ⟨y,hy⟩
    have e : y.val = x := d.equiv.injective hy
    exact e ▸ y.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

def iso (h : horizontal H = W) : H ≃* d.mapped H h :=
  MulEquiv.ofBijective (d.hom H h).rangeRestrict
    ⟨fun _ _ he => Subtype.ext (d.equiv.injective (congrArg Subtype.val he)),
      MonoidHom.rangeRestrict_surjective _⟩

lemma mapped_horizontal (h : horizontal H = W) : horizontal (d.mapped H h) = V := by
  ext x
  obtain ⟨z,rfl⟩ := d.S.surjective x
  rw [← d.mem]
  conv_rhs => rw [← h]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨u,rfl⟩ := d.t.surjective y
    rw [d.top] at he
    exact ⟨u,(d.send_mem H h _).mp (by rwa [d.send_inc]),d.S.injective he⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨d.t u,by rw [← d.send_inc,d.send_mem]; exact hu,d.top _⟩

lemma mapped_symm (h : horizontal H = W) :
    d.symm.mapped (d.mapped H h) (d.mapped_horizontal H h) = H := by
  ext x
  calc
    _ ↔ d.symm.send (d.send x) ∈ d.symm.mapped (d.mapped H h) (d.mapped_horizontal H h) := by
      rw [d.send_inv]
    _ ↔ _ := (d.symm.send_mem _ _ _).trans (d.send_mem H h _)

lemma mapped_bot (h : horizontal (⊥ : Subgroup (G C a)) = W) :
    d.mapped ⊥ h = ⊥ := by
  ext x
  obtain ⟨y,rfl⟩ := d.equiv.surjective x
  change d.send y ∈ _ ↔ d.send y ∈ _
  rw [d.send_mem,Subgroup.mem_bot,Subgroup.mem_bot]
  have e : d.send 1 = 1 := (d.hom ⊥ h).map_one
  exact ⟨fun hy => hy.symm ▸ e,fun hy => d.equiv.injective (hy.trans e.symm)⟩

lemma mapped_z (h : horizontal (Z C a) = W) : d.mapped (Z C a) h = Z C b := by
  apply le_antisymm
  · rintro _ ⟨⟨_,u,rfl⟩,rfl⟩
    exact ⟨_,(d.send_z u).symm⟩
  · rintro _ ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := d.S.surjective u
    rw [← d.send_z,d.send_mem]
    exact ⟨_,rfl⟩

end Transport
end TwoProfiles.Siblings
