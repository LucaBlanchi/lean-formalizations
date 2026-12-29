module

public import Proofs.FiniteControl
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter
open scoped Classical commutatorElement
noncomputable section

/-- Splitting of all central extensions. With perfectness this is the usual
central extension characterization of superperfect groups. -/
def Splits (G : Type) [Group G] : Prop :=
  ∀ (T : Type) [Group T] (p : T →* G), Function.Surjective p →
    p.ker ≤ Subgroup.center T → ∃ s : G →* T, ∀ x, p (s x) = x

variable {A B G T : Type} [Group A] [Group B] [Group G] [Group T]

theorem same_comm {p : T →* G} (hc : p.ker ≤ Subgroup.center T)
    {x y x' y' : T} (hx : p x = p x') (hy : p y = p y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  have E {a b : T} (h : p a = p b) (t : T) : a*t*a⁻¹ = b*t*b⁻¹ := by
    have hh := Subgroup.mem_center_iff.mp (hc (show b⁻¹*a ∈ p.ker by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel])) t
    calc
      _ = b*(b⁻¹*a*t)*a⁻¹ := by group
      _ = _ := by rw [← hh];group
  rw [commutatorElement_def,E hx]
  have hi := E hy x'⁻¹
  rw [mul_assoc,mul_assoc,← mul_assoc y,hi,commutatorElement_def]
  group

/-- Choose lifts agreeing on commutators as soon as the relations are central. -/
theorem lift_comm (h : Splits G) (π : A →* G) (hπ : Function.Surjective π)
    (X : A →* B) (hc : ∀ a b, π a = 1 → Commute (X a) (X b)) :
    ∃ t : G →* B, ∀ a b, t ⁅π a,π b⁆ = ⁅X a,X b⁆ := by
  let v := π.prod X
  let p := (MonoidHom.fst G B).comp v.range.subtype
  let q := (MonoidHom.snd G B).comp v.range.subtype
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨a,rfl⟩ := hπ x
    exact ⟨v.rangeRestrict a,rfl⟩
  have hz : p.ker ≤ Subgroup.center v.range := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := v.rangeRestrict_surjective x
    obtain ⟨b,rfl⟩ := v.rangeRestrict_surjective y
    change π a = 1 at hx
    apply Subtype.ext
    apply Prod.ext
    · change π b * π a = π a * π b
      simp [hx]
    · exact (hc a b hx).symm.eq
  obtain ⟨s,hs⟩ := h _ p hp hz
  refine ⟨q.comp s,fun a b => ?_⟩
  rw [MonoidHom.comp_apply,map_commutatorElement]
  have he : ⁅s (π a),s (π b)⁆ = ⁅v.rangeRestrict a,v.rangeRestrict b⁆ :=
    same_comm (p:=p) hz (hs _) (hs _)
  rw [he,map_commutatorElement]
  rfl

theorem central_rel (π : A →* G) (X Y : A →* B) (d : G →* B)
    (hc : ∀ a b, Commute (X a) (Y b)) (hd : ∀ a, X a * Y a = d (π a))
    (a b : A) (ha : π a = 1) : Commute (X a) (X b) := by
  have he := hd a
  rw [ha,map_one] at he
  rw [eq_inv_of_mul_eq_one_left he]
  exact (hc b a).symm.inv_left

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {f : ∀ i, G → K i}

def agreement (hf : Local L f) (g : ∀ i, G →* K i) : Subgroup G where
  carrier := {x | ∀ᶠ i in L, g i x = f i x}
  one_mem' := by simpa using hf.unit.mono (fun _ h => h.symm)
  mul_mem' {x y} hx hy := by
    filter_upwards [hf x y,hx,hy] with i hi h₁ h₂
    rw [hi,map_mul,h₁,h₂]
  inv_mem' {x} hx := by
    filter_upwards [hf.inv x,hx] with i hi h₁
    rw [hi,map_inv,h₁]

theorem Local.comm (hf : Local L f) (x y : G) : ∀ᶠ i in L, f i ⁅x,y⁆ = ⁅f i x,f i y⁆ := by
  filter_upwards [hf x y,hf.inv x,hf.inv y,hf (x*y) x⁻¹,hf (x*y*x⁻¹) y⁻¹] with i a b c d e
  rw [commutatorElement_def,commutatorElement_def,e,d,a,b,c]

theorem correct_center (h : Splits G) (hG : commutator G = ⊤)
    (hf : Local L f) (π : A →* G) (hπ : Function.Surjective π) (X : ∀ i, A →* K i)
    (hx : Tracks L (fun i => f i ∘ π) X)
    (hc : ∀ᶠ i in L, ∀ a b, π a = 1 → Commute (X i a) (X i b)) :
    ∃ g, Tracks L f g := by
  have ht : ∀ᶠ i in L, ∃ t : G →* K i, ∀ a b, t ⁅π a,π b⁆ = ⁅X i a,X i b⁆ :=
    hc.mono fun i hi => lift_comm h π hπ (X i) hi
  let g (i : ι) : G →* K i :=
    if e : ∃ t : G →* K i, ∀ a b, t ⁅π a,π b⁆ = ⁅X i a,X i b⁆ then e.choose else 1
  have H : commutator G ≤ agreement hf g := by
    rw [commutator_def,Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨a,rfl⟩ := hπ x
    obtain ⟨b,rfl⟩ := hπ y
    change ∀ᶠ i in L, g i _ = _
    filter_upwards [ht,hx a,hx b,hf.comm (π a) (π b)] with i hi ha hb he
    unfold g
    rw [dite_eq_left hi,hi.choose_spec,ha,hb,he]
    rfl
  rw [hG] at H
  exact ⟨g,fun x => H (Subgroup.mem_top x)⟩

end
end ZeroSeminorm.FiniteControl
