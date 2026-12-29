module
public import Proofs.Move
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}


def cut (U : Subgroup (D.G d)) : AddSubgroup (Z p) where
  carrier := {z | cen D d z ∈ U}
  zero_mem' := U.one_mem
  add_mem' := fun {x y} hx hy => show cen D d (x+y) ∈ U by rw [cen_add]; exact U.mul_mem hx hy
  neg_mem' := fun {x} hx => show cen D d (-x) ∈ U by
    have h : cen D d (-x) = (cen D d x)⁻¹ := by ext1 <;> simp
    rw [h]; exact U.inv_mem hx

theorem norm_iff (U : Subgroup (D.G d)) (y : D.G d) :
    y ∈ Subgroup.normalizer (U : Set (D.G d)) ↔ ∀ x ∈ U, D.b d x.v y.v ∈ cut U := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x hx
    have he := (h x).mp hx
    rw [conj,U.mul_mem_cancel_right hx] at he
    have he' : D.b d y.v x.v ∈ cut U := he
    simpa [b] using (cut U).neg_mem he'
  intro h x
  rw [conj]
  constructor
  · intro hx
    have he : D.b d y.v x.v ∈ cut U := by simpa [b] using (cut U).neg_mem (h x hx)
    exact U.mul_mem he hx
  intro he
  have hh := h _ he
  simp only [mul_v,cen_v,zero_add] at hh
  have hh' : D.b d y.v x.v ∈ cut U := by simpa [b] using (cut U).neg_mem hh
  exact (U.mul_mem_cancel_left hh').mp he

theorem cut_proper {B : AddSubgroup (Z p)} (hb : B ≠ ⊤) :
    B.map (bar p) ≠ ⊤ := by
  intro h
  have H (x : ZMod p × ZMod p) : ∃ v ∈ B, bar p v = x := by
    change x ∈ B.map (bar p)
    rw [h]; trivial
  apply hb
  apply top_unique
  intro x _
  obtain ⟨y,hy,hy'⟩ := H (bar p x)
  obtain ⟨t,ht⟩ := ker_bar (x := x-y) (by rw [map_sub,hy']; exact sub_self _)
  obtain ⟨z,hz,hz'⟩ := H t
  rw [← hz',small_bar] at ht
  simpa using B.add_mem (show x-y ∈ B by rw [ht]; exact B.nsmul_mem hz p) hy

theorem β_add (D : Data p K) (w x y : K × K) :
    D.β w (x+y) = D.β w x + D.β w y := by
  apply Prod.ext <;> simp [β,mul_add,add_mul,add_sub_add_comm]

def limit (D : Data p K) (w : K × K) (B : AddSubgroup (Z p)) :
    Submodule (ZMod p) (K × K) :=
  AddSubgroup.toZModSubmodule p ((B.map (bar p)).comap
    (⟨⟨D.β w,by apply Prod.ext <;> simp [β]⟩,β_add D w⟩ : (K × K) →+ (ZMod p × ZMod p)))

theorem limit_ne (D : Data p K) {w : K × K} (hw : w ≠ 0) {B : AddSubgroup (Z p)}
    (hb : B ≠ ⊤) : limit D w B ≠ ⊤ := by
  intro h
  apply cut_proper hb
  apply top_unique
  intro q _
  obtain ⟨y,rfl⟩ := D.β_onto hw q
  exact show y ∈ limit D w B by rw [h]; trivial

theorem in_limit {U : Subgroup (D.G d)} {w : K × K} (hw : w ∈ image U)
    {y : D.G d} (hy : y ∈ Subgroup.normalizer (U : Set (D.G d))) :
    y.π ∈ limit D w (cut U) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  change D.β (bar p x.v) (bar p y.v) ∈ (cut U).map (bar p)
  exact ⟨_,(norm_iff U y).mp hy x hx, D.bar_b d x.v y.v⟩

