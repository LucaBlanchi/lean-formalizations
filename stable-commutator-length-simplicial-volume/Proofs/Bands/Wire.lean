module
public import Proofs.Bands.Stitch

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {k l r : Bool} {z z' : PushoutI φ} {t : I}
  {S S' : ∀ i, Word I (A i)} {T T' : Bool → List I}

def Fresh (n : ℕ) (u : List ℕ) := u.Nodup ∧ ∀ x ∈ u, n ≤ x

lemma Fresh.perm {u v : List ℕ} {n : ℕ} (h : Fresh n u) (hp : u ~ v) :
    Fresh n v := ⟨hp.nodup h.1,fun x hx => h.2 x (hp.mem_iff.mpr hx)⟩

lemma Fresh.cons {u : List ℕ} {n : ℕ} (h : Fresh (n+1) u) : Fresh n (n::u) :=
  ⟨nodup_cons.mpr ⟨fun hn => by have := h.2 n hn;omega,h.1⟩,
    fun x hx => by rcases mem_cons.mp hx with rfl|e;exact le_rfl;exact Nat.le_of_succ_le (h.2 x e)⟩

omit [∀ i, Group (A i)] in
lemma one_seam (i : Bool) (x y : I) (a : A i) (k : Bool) :
    ∀ b ∈ one (A := A) i x y a k, b.seam = true := by
  by_cases e : i=k
  · subst k;simp [one,bar,takeSide]
  simp [one,bar,takeSide,e]

lemma back_one (i : Bool) (x y : I) (a : A i) (k : Bool) :
    one (A := A) i y x a⁻¹ k = (one (A := A) i x y a k).map Arrow.rev := by
  by_cases e : i=k
  · subst k;simp [one,bar,takeSide,Arrow.rev]
  simp [one,bar,takeSide,e]

omit [∀ i, Group (A i)] in
lemma length_one (i : Bool) (x y : I) (a : A i) :
    (one (A := A) i x y a false).length + (one (A := A) i x y a true).length = 1 := by
  cases i <;>simp [one,bar,takeSide]

theorem wire (p : Phrase φ i j l z) (x y n : ℕ) :
    ∃ S T S' T', Travels φ i j x y l false z S T ∧ Travels φ j i y x false l z⁻¹ S' T' ∧
      (∀ k, S' k ~ (S k).map Arrow.rev) ∧
      (∀ k a, a ∈ S k → a.seam = true) ∧ (∀ k, Fresh n (T k ++ T' k)) ∧
      (S false).length + (S true).length = (T true ++ T' true).length + 1 := by
  induction p generalizing x y n with
  | stop i l a =>
    rw [← map_inv]
    refine ⟨_,_,_,_,start_leg _ _ _ _ (by simp),start_leg _ _ _ _ (by simp),?_,one_seam i x y a,?_,length_one _ _ _ _⟩
    · intro k;rw [back_one]
    simp [Fresh]
  | @next i j l a z e p ih =>
    obtain ⟨S,T,S',T',u,v,w,t,h,r⟩ := ih n y (n+1)
    rw [mul_inv_rev,←map_inv]
    refine ⟨_,_,_,_,prepend a e u,
      postpend a⁻¹ (fun hl h => e hl ((Subgroup.inv_mem_iff _).mp h)) v,?_,?_,?_,?_⟩
    · intro k
      rw [back_one,map_append]
      exact ((w k).append_right _).trans perm_append_comm
    · intro k b hb
      exact (mem_append.mp hb).elim (one_seam i x n a k b) (t k b)
    · intro k
      apply (h k).cons.perm
      cases i <;> cases k <;> simp [lastPort]
      all_goals rw [← append_assoc]; exact perm_append_comm (l₁ := [n])
    have := length_one (A := A) i x n a
    cases i <;> simp only [length_append,lastPort] at * <;> simp at * <;> omega

end DiagonalAmalgam.Bands
