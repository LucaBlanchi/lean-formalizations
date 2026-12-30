module

public import Proofs.Top.Complement
public import Proofs.UniversalField

/-! Poincaré duality over the binary field for each projective space via complementary triangle products. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

variable {d : ℕ}

abbrev Hc (n d : ℕ) := Cohomology F (singular n) d
abbrev Hp (n d : ℕ) := H (Space n) d

lemma dual_unique {V : Type} [AddCommGroup V] [Module F V]
    (h : ∀ a b : V, a ≠ 0 → b ≠ 0 → a=b)
    (f g : V →ₗ[F] F) (p : f ≠ 0) (q : g ≠ 0) : f=g := by
  have t (r : V →ₗ[F] F) (l : r ≠ 0) (x : V) (w : x ≠ 0) : r x = 1 := by
    have e : r x ≠ 0 := by
      intro i
      apply l
      ext y
      by_cases k : y=0
      · simp [k]
      rw [h _ _ k w,i,LinearMap.zero_apply]
    exact (by decide : ∀ z : F, z ≠ 0 → z = 1) _ e
  ext x
  by_cases k : x=0
  · simp [k]
  exact (t _ p _ k).trans (t _ q _ k).symm

lemma coh_unique (a b : Hc n d) (p : a ≠ 0) (q : b ≠ 0) : a=b := by
  obtain ⟨E,_⟩ := Absolute.pairing F (singular n) d
  apply E.injective
  exact dual_unique (thin_unique (Affine.space_parity n d).1) _ _ (by simpa) (by simpa)

lemma coh_odd (p : d%2 = 1) (a : Hc n d) : a=0 := by
  obtain ⟨E,_⟩ := Absolute.pairing F (singular n) d
  apply E.injective
  ext x
  rw [high_vanish ((Affine.space_parity n d).2 p) x,map_zero,map_zero]

lemma cap_nonzero (p : d%2=0) (h : d ≤ 2*n) :
    ∃ a : cocycles F (singular n) d, cap ⊥ (Join.chain n) d a ≠ 0 := by
  obtain ⟨k,e⟩ : ∃ k, d = 2*k := ⟨d/2,by omega⟩
  subst d
  obtain ⟨l,e⟩ : ∃ l, n = k+l := ⟨n-k,by omega⟩
  subst n
  change ∃ a, evalCap ⊥ (Join.chain (k+l)) a (2*(k+l)-2*k) ≠ 0
  rw [show 2*(k+l)-2*k = 2*l by omega]
  exact nonzero_cap k l

lemma map_iso (_p : d%2=0) {f : Hc n d →ₗ[F] Hp n (2*n-d)} (z : Hc n d) (q : f z ≠ 0) :
    Function.Bijective f := by
  have t : z ≠ 0 := by rintro rfl;exact q (map_zero _)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    by_contra v
    exact q ((congrArg f (coh_unique _ _ t v)).trans h)
  intro x
  by_cases e : x = 0
  · exact ⟨0,by simp [e]⟩
  exact ⟨z,thin_unique (Affine.space_parity _ _).1 _ _ q e⟩

theorem duality (n d : ℕ) (h : d ≤ 2*n) (α : Hp n (2*n)) (p : α ≠ 0) :
    ∃ E : Hc n d ≃ₗ[F] Hp n (2*n-d),
      ∀ c : Chains F (singular n) (2*n), (relations F ⊥ (2*n)).mkQ c = α.val →
      ∀ a : cocycles F (singular n) d, (E ((coboundaries F (singular n) d).mkQ a)).val =
        cap ⊥ c d a := by
  obtain ⟨f,w,_⟩ := descends ⊥ α d h
  have b : Function.Bijective f := by
    by_cases q : d%2=0
    · obtain ⟨a,t⟩ := cap_nonzero q h
      have l : Join.alpha n ≠ 0 := by
        cases n
        · exact base_volume.1
        exact (Join.exact_volume _ (Nat.succ_pos _)).1
      have eq := thin_unique (Affine.space_bound n).thin (Join.alpha n) α l p
      have r : (relations F ⊥ (2*n)).mkQ (Join.chain n) = α.val := congrArg Subtype.val eq
      apply map_iso (f:=f) q ((coboundaries F (singular n) d).mkQ a)
      intro e
      exact t ((w _ r _).symm.trans (congrArg Subtype.val e))
    constructor
    · exact fun x y _ => (coh_odd (by omega) x).trans (coh_odd (by omega) y).symm
    intro x
    exact ⟨0,(map_zero f).trans (high_vanish ((Affine.space_parity n _).2 (by omega)) x).symm⟩
  exact ⟨LinearEquiv.ofBijective f b,w⟩

end CapVolume.Top
