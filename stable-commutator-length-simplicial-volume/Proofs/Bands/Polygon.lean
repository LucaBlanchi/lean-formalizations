module
public import Proofs.Bands.Atoms

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {q : ∀ i, Dual (A i)} {w t : List (PushoutI φ)} {m k : ℕ} {a b : ℝ}

def pin (A : Bool → Type u) [∀ i, Group (A i)] := one (A := A) false (0:ℕ) 0 1

lemma bound_route (U : List (Piece φ)) :
    Travels φ false false 0 0 false true (U.map Piece.elt).prod
      (fun p => cargo p U ++ pin A p) (fun p => tags p U) := by
  induction U with
  | nil =>
    simpa [pin,cargo,tags] using
      start_leg (φ := φ) (l := false) (r := true) false (0:ℕ) 0 1 (by simp)
  | cons a U ih =>
    simpa [cargo,tags] using attach a.ok ih

lemma cap_route (U : List (Piece φ)) :
    Travels φ false false 0 0 true true (U.map Piece.elt).prod
      (fun p => pin A p ++ (cargo p U ++ pin A p)) (fun p => tags p U) := by
  simpa [pin] using attach
    (start_leg (φ := φ) (l := true) (r := false) false (0:ℕ) 0 1 (by simp)) (bound_route U)

lemma capped_terms {U : List (Piece φ)} {W L : ∀ i, Word ℕ (A i)} (h : Stock 1 U W L m)
    {w : Route ℕ A} (hw : Span φ false false 0 0 true true (U.map Piece.elt).prod
      (fun p => pin A p ++ (cargo p U ++ pin A p)) (fun p => tags p U) w)
    (i : Bool) : Terms (i := i) (W i) (pin A i ++ L i) w := by
  refine ⟨h.term i,?_,?_,?_⟩
  · intro a ha
    exact (mem_append.mp ha).elim (one_seam false 0 0 1 i _) (h.paired i _)
  · refine (hw.items i).trans ?_
    have e : (pin A i).map Arrow.rev = pin A i := by
      unfold pin
      rw [← back_one,inv_one]
    rw [twice_add,append_assoc]
    have p := twice_perm (pin A i)
    rw [e] at p
    have hu := perm_append_comm (l₁ := cargo i U) (l₂ := pin A i)
    refine (hu.append_left _).trans ?_
    rw [← append_assoc]
    exact p.append (h.edges i)
  have f := h.fresh i
  apply (((hw.turns i).append_left _).nodup_iff).mpr
  rw [← append_assoc]
  cases i
  · exact f.1.append (by simp [lastPort]) (by
      intro a ha hb
      simp [lastPort] at hb
      have := f.2 a ha
      omega)
  simpa [lastPort] using f.1

theorem polygon (hi : ∀ i, Injective (φ i)) {d : ℝ} (hd : 0 ≤ d)
    (hq : ∀ i, QM d (q i)) (he : (q false).comp (push (φ false)) = (q true).comp (push (φ true)))
    (hw : Charges φ q w m a) (hv : w.prod = 1) : a ≤ m*d := by
  obtain ⟨U,W,L,rfl,h,rfl⟩ := hw 1
  obtain ⟨w,hw⟩ := cap_route U
  refine estimate hi hd (hq false) (hq true) he w hw.walk (hw.prod.trans hv) hw.safe _ _ _ _ m
    (capped_terms h hw false) (capped_terms h hw true) ?_
  have e := (hw.turns true).length_eq
  simp [lastPort] at e
  have p := length_one (A := A) false (0:ℕ) 0 1
  unfold pin;rw [length_append,length_append,e]
  have := h.count
  omega

end DiagonalAmalgam.Bands
