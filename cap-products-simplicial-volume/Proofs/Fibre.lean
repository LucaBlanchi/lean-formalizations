module

public import Proofs.FibreTower

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open CategoryTheory Module
namespace Tower

variable {Y : SSet.{u}} {N D s i j : ℕ}


theorem projects (T : Tower X K N D s) (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D))
    (hf : Fibre (s:=s) a f α β)
    (hs : cap ⊥ (representative ⊥ α) (s*D) (pow a s) = (T.C s).val) :
    T.Projects f β := by
  let c := representative ⊥ α
  let z := ∑ j : c.support, (c j * blocks a s j.val) •
    Finsupp.single (back (N-s*D) j.val) (1:K)
  have hz : (relations K ⊥ (N-s*D)).mkQ z = (T.C s).val := by
    refine Eq.trans ?_ hs
    unfold z
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul]
    change _ = (c j * blocks a s (front (s*D) j.val)) • classOf K ⊥ (back (N-s*D) j.val)
    rw [blocks_front a j.val le_rfl]
    rfl
  refine (push_respects f _ z ((represents ⊥ (T.C s)).2.trans hz.symm)).trans ?_
  let L : Chains K X (N-s*D) →ₗ[K] Chains K Y (N-s*D) := Finsupp.lmapDomain K K (f.app _)
  change (relations K ⊥ (N-s*D)).mkQ (L z) = β.val
  unfold z
  rw [map_sum,map_sum]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) hf
  rw [map_smul,map_smul]
  simp only [L, c, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,classOf]

theorem independent (T : Tower X K N D s) (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (hc : ∀ j ≤ s, cap ⊥ (representative ⊥ α) (j*D) (pow a j) = (T.C j).val)
    (hd : Dualizing ⊥ (representative ⊥ α)) (hl : Leray a f N s) :
    T.Independent f := by
  intro q I hI b u hu hz j₀
  let c := representative ⊥ α
  have hq : q ≤ N := (hI _ j₀.property).2.1.trans (Nat.sub_le _ _)
  have eq (j : I) : j.val*D+(N-j.val*D-q)=N-q := by
    have hg := (hI _ j.property).2.1
    have ht := (Nat.mul_le_mul_right D (hI _ j.property).1).trans T.fits
    omega
  let w (j : I) : cocycles K X (N-q) :=
    ⟨fun x => blocks a j.val x * (u j).val (back _ x), power_cup a (u j) j.val (eq j)⟩
  have hw : evalCap ⊥ c (∑ j, w j) q = 0 := by
    rw [evalCap, map_sum,map_sum]
    exact (sum_congr rfl fun j _ => power_cap a c (u j) j.val (T.C j.val)
      (hc _ (hI _ j.property).1) (eq j) (Nat.sub_add_cancel hq)).trans hz
  have hg : (∑ j, w j).val ∈ exacts K X (N-q) :=
    hd (N-q) (Nat.sub_le _ _) (∑ j, w j) (by
      change evalCap ⊥ c _ (N-(N-q)) = 0
      rw [show N-(N-q)=q by omega]
      exact hw)
  apply hl q hq I hI b _ j₀
  convert hg using 1
  funext x
  simp only [Submodule.coe_sum,Finset.sum_apply,w,hu]

theorem bundle [Fintype K] (a : cocycles K X D) (f : X ⟶ Y)
    (α : homology K (⊥ : X.Subcomplex) N)
    (β : homology K (⊥ : Y.Subcomplex) (N-s*D))
    (h : s*D ≤ N) (hd : 0 < D) (he : D%2=0)
    (hc : Dualizing ⊥ (representative ⊥ α)) (hf : Fibre (s:=s) a f α β)
    (hl : Leray a f N s) (hi : i ≤ s) :
    Fintype.card K ^ s * volume ⊥ β ≤ (Fintype.card K - 1) ^ s * volume ⊥ α ∧
    Fintype.card K ^ i * ((s+1-i) * bettiMax K Y (N-s*D)) ≤
      (Fintype.card K - 1) ^ i * volume ⊥ α := by
  obtain ⟨T,hT,hj⟩ := make a α h hd he
  rw [← hT]
  exact T.lower f β (T.projects a f α β hf (hj s le_rfl)) (T.independent a f α hj hc hl) hi

end Tower

end
end CapVolume
