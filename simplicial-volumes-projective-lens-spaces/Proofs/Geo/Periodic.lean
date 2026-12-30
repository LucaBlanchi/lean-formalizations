module

public import Proofs.Geo.Transfer

/-! Exactness on simplex orbits, with no division by the group order. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

lemma push_select (h : Order N r) (z : Sc A (Sphere N) (n+1)) :
    push (πL h) (select h (deckSum h z)) = push (πL h) z := by
  have t := congrArg (push (πL h)) (resolve h z)
  simp only [map_sum,push_stepShift] at t
  rwa [deckSum_eq,map_sum,map_sum]

lemma transfer_inj : Function.Injective (transfer (A:=A) (n:=n+1) (h:=h)) := by
  have l (z : Sc A (Lens h) (n+1)) : push (πL h) (select h (transfer z)) = z :=
    (push_select h (up z)).trans (push_up z)
  exact Function.LeftInverse.injective (g:=fun y => push (πL h) (select h y)) l

lemma stepDiff_stepSweep (h : Order N r) (s : ℕ) :
    stepDiff h (stepSweep h c s) = stepShift h s c - c := by
  induction s with
  | zero => simp [stepSweep]
  | succ s ih =>
    rw [show stepSweep h c (s+1) = stepSweep h c s + stepShift h s c from sum_range_succ _ _,map_add,
      ih,stepDiff_eq,←stepShift_add,Nat.cast_succ,add_comm (1 : ZMod r)]
    abel

lemma stepDiff_of_push (h : Order N r) (v : Sc A (Sphere N) n) (p : push (πL h) v = 0) :
    ∃ w, stepDiff h w = v := by
  let f : Sc A (Sphere N) n →ₗ[A] Sc A (Sphere N) n := applyCell fun x =>
    stepSweep h (cell (chosen (post (πL h) x))) (tag h x).val
  have e : (stepDiff h).comp f = LinearMap.id - up.comp (push (πL h)) := by
    refine cell_ext fun x => ?_
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,f,applyCell_cell,
      stepDiff_stepSweep,ZMod.natCast_zmod_val,stepShift_cell,tag_eq,push_cell,up]
  refine ⟨f v,?_⟩
  have t := LinearMap.congr_fun e v
  rwa [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,p,
    map_zero,sub_zero] at t

lemma inv_stepShift {v : Sc A (Sphere N) n} (e : stepDiff h v = 0) (a : ZMod r) :
    stepShift h a v = v := by
  have q (s : ℕ) : stepShift h (s : ZMod r) v = v := by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.cast_succ,stepShift_add,sub_eq_zero.mp e,LinearMap.id_apply,ih]
  simpa only [ZMod.natCast_zmod_val] using q a.val

lemma deckSum_of_stepDiff {v : Sc A (Sphere N) (n+1)} (e : stepDiff h v = 0) :
    ∃ w, deckSum h w = v := by
  have t := resolve h v
  simp only [inv_stepShift e] at t
  refine ⟨select h v,?_⟩
  rw [deckSum_eq]
  exact (Fintype.sum_equiv (Equiv.neg _) _ _ (by intro i; simp)).trans t

lemma stepDiff_of_deckSum {v : Sc A (Sphere N) (n+1)} (e : deckSum h v = 0) :
    ∃ w, stepDiff h w = v :=
  stepDiff_of_push h v (by rw [←push_select h v,e,map_zero,map_zero])

lemma altern_exact (s : Bool) {v : Sc A (Sphere N) (n+1)} (e : altern h s v = 0) :
    ∃ w, altern h (!s) w = v := by
  cases s
  · exact stepDiff_of_deckSum (h:=h) e
  exact deckSum_of_stepDiff (h:=h) e

lemma altern_sq (s : Bool) (v : Sc A (Sphere N) n) : altern h s (altern h (!s) v) = 0 := by
  cases s
  · exact deckSum_stepDiff _ _
  exact stepDiff_deckSum _ _

lemma bd_altern (s : Bool) (v : Sc A (Sphere N) (n+1)) :
    bd (altern h s v) = altern h s (bd v) := by
  cases s
  · exact bd_deckSum _ _
  exact bd_stepDiff _ _

end CyclicBar.Geo
