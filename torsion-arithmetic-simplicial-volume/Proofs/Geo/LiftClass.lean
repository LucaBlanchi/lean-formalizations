module

public import Proofs.Geo.Complete

/-! Every residual cocycle is controlled by one integral class and one torsion class. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

omit [Fact p.Prime] in
lemma exact_red {f : X _⦋d⦌ → ℤ} (e : f ∈ exacts ℤ X d) :
    red p k f ∈ exacts (Mod p k) X d := by
  cases d with
  | zero =>
    rw [show f = 0 from e,show red p k (0 : X _⦋0⦌ → ℤ) = 0 by ext;simp [red]]
    exact zero_mem _
  | succ d =>
    obtain ⟨u,rfl⟩ : ∃ u, δ ℤ u = f := e
    exact ⟨_,(red_δ _ _ _).symm⟩

omit [Fact p.Prime] in
lemma red_diff (a b : cocycles (Mod p k) X d) (f g : X _⦋d⦌ → ℤ)
    (e : a.val = red p k f) (w : b.val = red p k g)
    (q : ∃ u, f-g-(p:ℤ)^k • u ∈ exacts ℤ X d) : cl a = cl b := by
  obtain ⟨u,hu⟩ := q
  rw [←sub_eq_zero,cl,cl,←map_sub]
  apply (cl_zero _).mpr
  change a.val - b.val ∈ _
  have z : (p:Mod p k)^k = 0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  rw [e,w,show red p k f - red p k g = red p k (f-g-(p:ℤ)^k • u) by
    funext x;simp [red,z]]
  exact exact_red hu

lemma lift_residue (a : cocycles (Mod p k) X d) :
    ∃ (f : X _⦋d⦌ → ℤ) (b : cocycles ℤ X (d+1)), a.val = red p k f ∧
      δ ℤ f = (p:ℤ)^k • b.val ∧ (p:ℤ)^k • cl b = 0 := by
  obtain ⟨f,e⟩ := red_surj a.val
  have v := δ_coc a
  rw [←e,←red_δ] at v
  obtain ⟨b,t⟩ := red_kernel _ v
  have g : δ ℤ (δ ℤ f) = 0 := funext (δ_closed ℤ f)
  rw [t,δ_smul] at g
  let z : cocycles ℤ X (d+1) := ⟨b,δ_class (δ_cancel _ 0 (g.trans (smul_zero _).symm))⟩
  refine ⟨f,z,e.symm,t,?_⟩
  rw [cl,←map_smul]
  exact (cl_zero _).mpr ⟨f,t⟩

omit [Fact p.Prime] in lemma split_residue (a : cocycles (Mod p k) X d)
    (b : cocycles ℤ X (d+1)) (f : X _⦋d⦌ → ℤ) (r : a.val = red p k f)
    (e : δ ℤ f = (p:ℤ)^k • b.val) (b' : cocycles ℤ X (d+1))
    (g : X _⦋d⦌ → ℤ) (v : δ ℤ g = (p:ℤ)^k • b'.val) (w : cl b = cl b') :
    ∃ x : cocycles ℤ X d, ∀ y : cocycles ℤ X d, ∀ u : Cohomology ℤ X d,
      cl x = cl y + (p:ℤ)^k • u →
      ∀ a' : cocycles (Mod p k) X d, a'.val = red p k (y.val+g) → cl a = cl a' := by
  have l : cl (b-b') = 0 := by unfold cl at *;rw [map_sub,w,sub_self]
  obtain ⟨t,z⟩ : ∃ t, δ ℤ t = b.val-b'.val := (cl_zero _).mp l
  let x : cocycles ℤ X d := ⟨f-g-(p:ℤ)^k • t,δ_class (by
    rw [δ_sub,δ_sub,e,v,δ_smul,z,smul_sub,sub_self])⟩
  refine ⟨x,?_⟩
  intro y u h a' ha'
  obtain ⟨c,rfl⟩ := cl_onto u
  have p' : cl (x-(y+(p:ℤ)^k • c)) = 0 := by
    unfold cl at *
    rw [map_sub,map_add,map_smul,h,sub_self]
  refine red_diff _ _ _ _ r ha' ⟨t+c.val,?_⟩
  have q := (cl_zero _).mp p'
  change f-g-(p:ℤ)^k • t - (y.val+(p:ℤ)^k • c.val) ∈ _ at q
  rwa [smul_add,show f-(y.val+g)-((p:ℤ)^k • t+(p:ℤ)^k • c.val) =
    f-g-(p:ℤ)^k • t - (y.val+(p:ℤ)^k • c.val) by abel]

end Profile

end CapVolume
