module

public import Proofs.Residues
public import Proofs.Refine

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

def fibreMod (α : B →* MulAut A) (m : ℕ) := (powers A m).map (inl (φ:=α))
lemma fibreMod_mem {g : Ext α} : g ∈ fibreMod α m ↔ g.right = 1 ∧ g.left ∈ powers A m := by
  constructor
  · rintro ⟨a,ha,rfl⟩; exact ⟨rfl,ha⟩
  rintro ⟨hr,hl⟩; exact ⟨_,hl,(fibre_identity hr).symm⟩

instance fibreMod_normal : (fibreMod α m).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨a,ha,rfl⟩ g
  rw [conjugate_inl]
  exact ⟨_,power_uniform _ _ ha,rfl⟩

lemma fibreMod_le (h : m ∣ n) : fibreMod α n ≤ fibreMod α m :=
  Subgroup.map_mono (power_le h)

def Level (U : Subgroup (Ext α)) (p : U →* D) (m : ℕ) :=
  Function.Surjective p ∧ ∀ x : U, p x = 1 ↔ x.val ∈ fibreMod α m

abbrev canon (U : Subgroup (Ext α)) (m : ℕ) :=
  ((QuotientGroup.mk' (fibreMod α m)).comp U.subtype).rangeRestrict

lemma canonical (U : Subgroup (Ext α)) (m : ℕ) : Level U (canon U m) m := by
  refine ⟨MonoidHom.rangeRestrict_surjective _,?_⟩
  intro x; rw [← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff _

lemma Level.factor (hp : Level U p m) (hs : Level U s n) (h : m ∣ n) :
    ∃ u : E →* D, Refines p s u := by
  have he : s.ker ≤ p.ker := fun x hx =>
    (hp.2 x).mpr (fibreMod_le h ((hs.2 x).mp hx))
  obtain ⟨r,hr⟩ := hs.1.hasRightInverse
  exact ⟨s.liftOfRightInverseAux r hr p he,hs.1,s.liftOfRightInverseAux_comp_apply r hr p he⟩

lemma Refines.unique {p : G →* D} {s : G →* E} {v : E →* D}
    (h : Refines p s u) (k : Refines p s v) : u = v := by
  apply MonoidHom.ext
  intro x; obtain ⟨a,rfl⟩ := h.onto x; rw [h.agree,k.agree]

lemma Level.on_fibre (hp : Level U p m) (a : p.ker) :
    a.val.val.right = 1 ∧ a.val.val.left ∈ powers A m :=
  fibreMod_mem.mp ((hp.2 a.val).mp a.property)

def Level.embed (hp : Level U p m) : p.ker →* A where
  toFun a := a.val.val.left
  map_one' := rfl
  map_mul' x y := by
    change x.val.val.left * α x.val.val.right y.val.val.left = _
    rw [(hp.on_fibre x).1,map_one]; rfl

lemma Level.inj (hp : Level U p m) : Function.Injective hp.embed := by
  intro a b he
  exact Subtype.ext (Subtype.ext (SemidirectProduct.ext he
    ((hp.on_fibre a).1.trans (hp.on_fibre b).1.symm)))

end ProfiniteFibres.Ordinary
