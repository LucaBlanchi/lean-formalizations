module

public import Proofs.Table
public import Proofs.Line

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}


namespace G
open Characters

lemma central_z (x : K) : z C a x ∈ Subgroup.center (G C a) :=
  Subgroup.mem_center_iff.mpr fun g => mul_inv_eq_iff_eq_mul.mp (conj_z g x)

lemma eq_z {x : K} {y : G C a} (h : IsConj y (z C a x)) : y = z C a x := by
  obtain ⟨g,e⟩ := isConj_iff.mp h.symm
  exact e.symm.trans (conj_z _ _)

lemma on_z (d : ClassMap (G C a) (G C b)) (x : K) : ∃ y, d.f (z C a x) = z C b y := by
  obtain ⟨u,rfl⟩ := C.onto x
  have he := d.powers (inc C a u) p
  rw [inc_p,p_pow] at he
  exact ⟨_,eq_z he⟩

lemma on_center [Finite K] (d : ClassMap (G C a) (G C b)) :
    ∃ S : K ≃+ K, ∀ x, d.f (z C a x) = z C b (S x) := by
  choose s hs using on_z d
  have hi : Function.Injective s := by
    intro x y he
    apply z_inj (C := C) (a := a)
    apply eq_z
    rw [← d.classes,hs,hs,he]
  refine ⟨{ Equiv.ofBijective s ⟨hi,Finite.injective_iff_surjective.mp hi⟩ with
    map_add' := ?_ },hs⟩
  intro x y
  have h := d.central (z C a x) (z C a y) (central_z _) (by rw [hs]; exact central_z _)
  rw [z_mul,hs,hs,hs,z_mul] at h
  exact z_inj (eq_z h)

lemma stab {x : G C a} {w : K} :
    IsConj x (z C a w * x) ↔ ∃ g, defect g x = w := by
  rw [isConj_iff]
  refine exists_congr fun g => ?_
  rw [conj,mul_left_inj,z_inj.eq_iff]

lemma inside {x : G C a} (h : x.t = 0) (w : K) :
    IsConj x (z C a w * x) ↔ ∃ c : ZMod p, c • (a * C.top x.v) = w := by
  rw [stab]
  simp only [defect,h,zero_smul,sub_zero]
  exact ⟨by rintro ⟨g,hg⟩; exact ⟨g.t,hg⟩,by rintro ⟨c,hc⟩; exact ⟨⟨0,c⟩,hc⟩⟩

lemma outside (ha : a ≠ 0) {x : G C a} (h : x.t ≠ 0) (w : K) :
    IsConj x (z C a w * x) := by
  obtain ⟨u,hu⟩ := C.onto ((x.t⁻¹ • (-w))/a)
  apply stab.mpr
  refine ⟨inc C a u,?_⟩
  rw [defect,t_inc,v_inc,hu,mul_div_cancel₀ _ ha,smul_inv_smul₀ h,zero_smul,
    zero_sub,neg_neg]

lemma corr (d : ClassMap (G C a) (G C b)) (S : K ≃+ K)
    (hs : ∀ x, d.f (z C a x) = z C b (S x)) (x : G C a) (w : K) :
    IsConj x (z C a w * x) ↔ IsConj (d.f x) (z C b (S w) * d.f x) := by
  have e := d.central (z C a w) x (central_z _) (by rw [hs]; exact central_z _)
  rw [hs] at e
  rw [← d.classes]
  exact ⟨fun h => h.trans e,fun h => h.trans e.symm⟩

theorem table_iso [Finite K] (ha : a ≠ 0) (hb : b ≠ 0) (hk : p < Nat.card K)
    (d : ClassMap (G C a) (G C b)) : Nonempty (G C a ≃* G C b) := by
  obtain ⟨S,hs⟩ := on_center d
  refine iso_of_lines ha hb S (fun x => ?_) C
  obtain ⟨u,rfl⟩ := C.onto x
  let y := inc C a u
  have ht : (d.f y).t = 0 := by
    by_contra hn
    have sur : Function.Surjective (fun c : ZMod p => c • (a * C.top u)) := fun w =>
      (inside (x := y) rfl w).mp ((corr d S hs y w).mpr (outside hb hn _))
    exact hk.not_ge ((Nat.card_le_card_of_surjective _ sur).trans_eq (Nat.card_zmod p))
  have top : S (C.top u) = C.top (d.f y).v := by
    have h := d.powers y p
    have he : y^p = z C a (C.top u) := inc_p _
    rw [he,hs,p_pow,ht,zero_smul,smul_zero,add_zero] at h
    exact z_inj (eq_z h)
  obtain ⟨c,hc⟩ := (inside ht _).mp ((corr d S hs y (a*C.top u)).mp
    ((inside (x := y) rfl _).mpr ⟨1,one_smul _ _⟩))
  exact ⟨c,by rw [top]; exact hc.symm⟩

end G
end TwoProfiles.Siblings
