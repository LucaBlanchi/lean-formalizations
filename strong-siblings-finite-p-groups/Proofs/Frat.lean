module
public import Proofs.Group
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

def image (U : Subgroup (D.G d)) : Submodule (ZMod p) (K × K) :=
  AddSubgroup.toZModSubmodule p
    { carrier := π '' (U : Set (D.G d))
      zero_mem' := ⟨1,U.one_mem,π_one⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨x*y,U.mul_mem hx hy,π_mul _ _⟩
      neg_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨x⁻¹,U.inv_mem hx,π_inv _⟩ }

theorem mem_image {x : K × K} {U : Subgroup (D.G d)} :
    x ∈ image U ↔ ∃ y ∈ U, π y = x := Iff.rfl
theorem π_mem {x : D.G d} {U : Subgroup (D.G d)} (h : x ∈ U) :
    π x ∈ image U := ⟨x,h,rfl⟩

theorem π_surj : Function.Surjective (π (D := D) (d := d)) :=
  fun x => ⟨⟨liftV p x,0⟩,bar_lift _⟩

theorem v_pow (x : D.G d) (n : ℕ) : (x^n).v = n • x.v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_v,ih,add_smul,one_smul]

theorem image_proper {U : Subgroup (D.G d)} (h : U ≠ ⊤) : image U ≠ ⊤ := by
  intro hi
  have H (x : K × K) : ∃ y ∈ U, π y = x := mem_image.mp (hi ▸ Submodule.mem_top)
  have Hv (v : V p K) : ∃ x ∈ U, x.v = v := by
    obtain ⟨x,hx,he⟩ := H (bar p v)
    obtain ⟨w,hw⟩ := ker_bar (x := v-x.v) (by rw [map_sub,← he]; exact sub_self _)
    obtain ⟨y,hy,hy'⟩ := H w
    refine ⟨x*y^p,U.mul_mem hx (U.pow_mem hy p),?_⟩
    rw [mul_v,v_pow,← small_bar,show bar p y.v = w from hy',← hw]; abel
  have Hc (z : Z p) : cen D d z ∈ U := by
    obtain ⟨u,hu⟩ := exists_ne (0 : K × K)
    obtain ⟨x,hx,he⟩ := H u
    obtain ⟨y,hy⟩ := b_prim (he ▸ hu : x.π ≠ 0) z
    obtain ⟨w,hw,hw'⟩ := Hv y.v
    rw [comm,← hw',← comm] at hy
    rw [← hy]
    exact U.mul_mem (U.mul_mem (U.mul_mem hx hw) (U.inv_mem hx)) (U.inv_mem hw)
  apply h
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := Hv x.v
  rw [show x = y * cen D d (x.z-y.z) by ext1 <;> simp [he]]
  exact U.mul_mem hy (Hc _)

def pre (D : Data p K) (d : K) (L : Submodule (ZMod p) (K × K)) :
    Subgroup (D.G d) where
  carrier := {x | x.π ∈ L}
  one_mem' := by simp
  mul_mem' := fun {x y} hx hy => show π (x*y) ∈ L by rw [π_mul]; exact L.add_mem hx hy
  inv_mem' := fun {x} hx => show π x⁻¹ ∈ L by rw [π_inv]; exact L.neg_mem hx
theorem pre_proper {L : Submodule (ZMod p) (K × K)} (h : L ≠ ⊤) :
    pre D d L ≠ ⊤ := by
  intro he
  apply h
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := π_surj (D := D) (d := d) x
  exact show y ∈ pre D d L by rw [he]; trivial

theorem frat_iff (x : D.G d) : x ∈ frattini (D.G d) ↔ x.π = 0 := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨y,hy⟩ := D.β_onto hn (1,0)
    let L : (K × K) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => (D.β v y).1
        map_add' := by
          intro v w
          simp [β,add_mul,mul_add,add_sub_add_comm]
        map_smul' := by intro a v; simp [β,← smul_sub] }
    have hL : L x.π = 1 := congrArg Prod.fst hy
    have ne : LinearMap.ker L ≠ ⊤ := fun he => one_ne_zero (α := ZMod p)
      (hL.symm.trans (DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) _))
    apply pre_proper (D := D) (d := d) ne
    apply frattini_nongenerating
    by_contra hh
    apply image_proper hh
    apply top_unique
    intro w _
    have ht : w - L w • x.π ∈ image (pre D d L.ker ⊔ frattini (D.G d)) := by
      obtain ⟨z,hz⟩ := π_surj (D := D) (d := d) (w - L w • x.π)
      refine ⟨z, (show pre D d L.ker ≤ _ from le_sup_left) ?_,hz⟩
      change L z.π = 0
      rw [hz,map_sub,map_smul,hL,smul_eq_mul,mul_one]; exact sub_self _
    simpa using (image (pre D d L.ker ⊔ frattini (D.G d))).add_mem ht
      ((image _).smul_mem (L w) (π_mem ((show frattini (D.G d) ≤ _ from le_sup_right) hx)))
  intro hx
  simp only [frattini,Order.radical,Subgroup.mem_iInf]
  intro U hU
  have he : pre D d (image U) = U := by
    have hle : U ≤ pre D d (image U) := fun _ h => π_mem h
    exact (hle.eq_or_lt.resolve_right fun hl =>
      pre_proper (image_proper hU.1) (hU.2 _ hl)).symm
  rw [← he]
  exact show π x ∈ image U by rw [hx]; exact Submodule.zero_mem _

