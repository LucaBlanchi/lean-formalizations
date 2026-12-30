module

public import Proofs.Geo.Coeffs

/-! Detection of integral fundamental cycles by reduction to characteristic two. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

lemma projective_even (k : ℕ) : Weightless F (EvenRP (k+1)) (2*(k+1)) (2^(k+1)) :=
  (geometric_min (n:=2*k+1) (h:=order_two _) le_rfl (even_closed (k+1)) (even_min k)
    (even_basis _ (Nat.succ_ne_zero k))).1

lemma projective_odd (k : ℕ) :
    Weightless F (Odd 2 k) (2*k+1) (2^k) ∧
      pair (allowed_odd k 2) (2*k+1) (oddTest k) (oddClass 2 k) = 1 :=
  geometric_min (h:=allowed_odd k 2) le_rfl (odd_closed (by decide) k) (odd_min k)
    (odd_basis 2 k)

lemma lens_odd (hm : 4 ∣ r) (k : ℕ) :
    Weightless F (Odd r (k+1)) (2*(k+1)+1) (3*2^k) ∧
      pair (allowed_odd (k+1) r) (2*(k+1)+1) (oddTest (k+1)) (oddClass r (k+1)) = 1 :=
  geometric_min (h:=allowed_odd (k+1) r) le_rfl (odd_closed (by omega) (k+1)) (lens_min hm k)
    (odd_basis r (k+1))

def terms (z : Sc A (Lens h) (n+1)) : Formal A (ZMod r) :=
  z.support.toList.map fun x => (z x,read x)

lemma terms_degree (z : Sc A (Lens h) (n+1)) : Degree (terms z) n := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  exact read_length x

lemma terms_closed {z : Sc A (Lens h) (n+2)} (e : bd z = 0) : Closed (terms z) := by
  intro f
  have t := pair_bd (fun w => (f w : A)) z
  rw [e,map_zero,pair_sum] at t
  simp only [terms,List.map_map,Finset.sum_map_toList,Function.comp_apply]
  simpa only [signed_int] using t.symm

lemma terms_red (φ : A →+* R) (z : Sc A (Lens h) (n+1)) (f : Word (ZMod r) → F) :
    CyclicBar.eval (reduction (read4 φ (terms z))) f = pair h n f (coeff (red.comp φ) z) := by
  have t := red_eval (read4 φ (terms z)) (fun w => ((f w).val : R))
  simp only [red_cast] at t
  rw [←t,pair_coeff]
  simp only [eval4,read4,terms,List.map_map,Finset.sum_map_toList,Function.comp_apply,map_sum,
    map_mul,red_cast,RingHom.comp_apply]

lemma generator_test (hr : 2 ∣ r) (φ : A →+* F) (e :
    pair (allowed_odd k r) (2*k+1) (oddTest k) (oddClass r k) = 1)
    {z : Sc A (Odd r k) (2*k+2)} (hz : Basis Set.univ z) :
    pair (allowed_odd k r) (2*k+1) (oddTest k) (coeff φ z) = 1 := by
  obtain ⟨a,u,w⟩ := (odd_basis r k).units hz
  have t := coeff_fills φ w
  rw [map_sub,coeff_smul,coeff_oddClass] at t
  have q := annihilate (odd_closed hr k) t
  have ha := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ (u.map φ).ne_zero
  rwa [ha,one_smul,map_sub,e,sub_eq_zero] at q

lemma terms_detect (hr : 2 ∣ r) (φ : A →+* R) (e :
    pair (allowed_odd k r) (2*k+1) (oddTest k) (oddClass r k) = 1)
    {z : Sc A (Odd r k) (2*k+2)} (hz : Basis Set.univ z) : detected φ k (terms z) := by
  rw [detected,terms_red]
  exact generator_test hr _ e hz

end CyclicBar.Geo
