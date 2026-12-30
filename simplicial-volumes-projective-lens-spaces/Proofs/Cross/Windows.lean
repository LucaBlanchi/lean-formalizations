module

public import Proofs.Cross.Angles
public import Proofs.Cross.Depth

/-! A cover of each odd lens by dimension plus one open sets. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def window (r i : ℕ) (u : ℂ) :=
  {x : Pt | ∀ a : ZMod r, a ≠ 0 → (phase (expand a) * (u * x i)).re < (u * x i).re}

lemma window_open (l : 1 < r) (i : ℕ) (u : ℂ) : OpenSector (window r i u) where
  isOpen := by
    simp only [window,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)
  away := by
    intro e
    have t : (1:ZMod r) ≠ 0 := by
      intro q
      have g := ZMod.val_one'' l.ne'
      rw [q,ZMod.val_zero] at g
      contradiction
    simpa using e _ t
  smul t h x e a q := by
    have f (z y : ℂ) : z * (t • y) = t • (z * y) := mul_smul_comm _ _ _
    simp only [Pi.smul_apply,f,Complex.smul_re,smul_eq_mul]
    exact mul_lt_mul_of_pos_left (e a q) h
  add x e y f a q := by
    simp only [Pi.add_apply,mul_add,Complex.add_re]
    exact add_lt_add (e a q) (f a q)

lemma window_inj (h : Order N r) (i : ℕ) (u : ℂ) :
    Set.InjOn (πL h) (sliceD N (window r i u)) := by
  intro x hx y hy q
  obtain ⟨a,rfl⟩ := eq_fiber.mp q
  by_cases e : a = 0
  · rw [e,deck_zero];rfl
  have t (w : Sphere N) (g : w ∈ sliceD N (window r i u)) (b : ZMod r) (v : b ≠ 0) :
      (u * (deck h b w).val i).re < (u * w.val i).re := by
    change (u * (phase (expand b) * w.val i)).re < _
    rw [mul_left_comm]
    exact g b v
  have f := t _ hx (-a) (neg_ne_zero.mpr e)
  rw [←ContinuousMap.comp_apply,←deck_add,neg_add_cancel,deck_zero] at f
  exact False.elim ((t _ hy a e).not_ge f.le)

lemma all_windows (k r : ℕ) [NeZero r] (l : 1 < r) :
    Depth (2*k+2) (Set.univ : Set (Odd r k)) := by
  obtain ⟨w,_,v⟩ := off_axis r
  let D (z : Fin (k+1) × Bool) := window r z.1.val (if z.2 then 1 else w)
  let h := allowed_odd k r
  have e := tile_depth h D (fun _ => window_open l _ _) (fun _ => window_inj h _ _) univ
  have q : {x | ∃ i ∈ (univ : Finset (Fin (k+1) × Bool)), x ∈ tileD h (D i)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := πL_surj _ x
    obtain ⟨j,t,g⟩ := exists_coord y
    let i : Fin (k+1) := ⟨j,by omega⟩
    obtain ⟨b,f⟩ : ∃ b : Bool, let z := (if b then (1:ℂ) else w)*y.val j
      z^r ≠ (starRingEnd ℂ z)^r := by
      rcases v _ g with d|d
      · exact ⟨true,by simpa using d⟩
      exact ⟨false,d⟩
    obtain ⟨a,m⟩ := untied _ f
    refine ⟨(i,b),mem_univ _,deck h a y,?_,πL_deck _ _⟩
    intro c u
    let z := if b then (1:ℂ) else w
    change (phase (expand c) * (z * (phase (expand a) * y.val j))).re <
      (z * (phase (expand a) * y.val j)).re
    rw [mul_left_comm z]
    exact m c u
  rw [q,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    show (k+1)*2 = 2*k+2 by omega] at e
  exact e

end CyclicBar.Geo
