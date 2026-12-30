module
public import Proofs.Bands.Fill

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

def Terms (W L : Word I (A i)) (w : Route I A) :=
  (∀ a ∈ W, a.seam = false ∧ a.src = a.dst) ∧ (∀ a ∈ L, a.seam = true) ∧
  stock i w ~ twice L ++ W ∧ ((W.map Arrow.src) ++ tips i w).Nodup

lemma bound_piece {w : Route I A} {F : Sheets I A} {R : Word I B}
    (h : Filling φ x w R F) (hi : ∀ i, Injective (φ i))
    {d : ℝ} (hd : 0 ≤ d) {q : Dual (A i)} (hq : QM d q)
    {W L : Word I (A i)} (hm : Terms (i := i) W L w) :
    ∃ V, valid V ∧ V.flatten ~ R.map (orient i) ∧
      sumOn (fun a => q (atom a.val)) W + traceOn (q.comp (push (φ i))) V ≤
        ((L.length:ℝ) - (F i).length) * d := by
  refine remnant hd hq (φ i) (hi _) (F i) (h.disks _) L W _ hm.2.1 hm.1 ?_ ?_ ?_
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    cases i <;> exact h.seams b hb
  · have hh := (h.supply i).symm.trans (hm.2.2.1.append_right _)
    rw [rest,map_map,← append_assoc]
    exact hh
  have n := ((h.exits i).append_left _).nodup hm.2.2.2
  rw [← append_assoc] at n
  rw [rest,map_append,map_map,map_map]
  exact n.of_append_left

lemma estimate (hi : ∀ i, Injective (φ i)) {d : ℝ} (hd : 0 ≤ d)
    {q : Dual (A false)} {p : Dual (A true)} (hq : QM d q) (hp : QM d p)
    (he : q.comp (push (φ false)) = p.comp (push (φ true)))
    (w : Route I A) (h : Across false x w true x) (hv : value φ w = 1) (hs : standard φ w)
    (W L : Word I (A false)) (T M : Word I (A true)) (m : ℕ)
    (hL : Terms (i := false) W L w) (hM : Terms (i := true) T M w)
    (hc : L.length + M.length ≤ m + (tips true w).length + 1) :
    sumOn (fun a => q (atom a.val)) W + sumOn (fun a => p (atom a.val)) T ≤ m*d := by
  obtain ⟨R,F,f⟩ := fill hi _ h hv hs
  obtain ⟨U,hu,a,u⟩ := bound_piece f hi hd hq hL
  obtain ⟨V,hv,b,v⟩ := bound_piece f hi hd hp hM
  have hn := (f.exits false).nodup hL.2.2.2.of_append_right
  have eq := matching hq _ _ he R U V hu hv (by change U.flatten ~ R.map id at a;simpa using a)
    b hn.of_append_left
  rw [eq] at u
  have hcount : L.length + M.length ≤ m + ((F false).length + (F true).length) := by
    have := (f.exits true).length_eq
    simp at this
    rw [f.count];omega
  have hr := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcount) hd
  push_cast at hr
  linarith

end DiagonalAmalgam.Bands
