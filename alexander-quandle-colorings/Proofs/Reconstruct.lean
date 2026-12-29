module
public import Proofs.Cycle
@[expose] public section
noncomputable section
namespace Alexander
open Finset
variable {A B I : Type} [AddCommGroup A] [AddCommGroup B] [Fintype I]

open Function
open scoped Classical

def sameTests (r : A →+ A) (s : B →+ B) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (X : Matrix J J ℤ), test r X = test s X

variable [Fintype A] [Fintype B]
theorem periodic {r : A →+ A} (h : Bijective r) :
    ∃ n : ℕ, 0 < n ∧ (⇑r)^[n] = id := by
  let e := Equiv.ofBijective r h
  have H (n : ℕ) : (⇑r)^[n] = ⇑(e ^ n : Equiv.Perm A) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ, ih, pow_succ]; rfl
  exact ⟨_,orderOf_pos (e : Equiv.Perm A), by rw [H,pow_orderOf_eq_one]; rfl⟩

variable (r : A →+ A) (s : B →+ B)
def clean (u : I → I) (P : (I → A) → Prop) (T : Finset I) (x : I → A) :=
  P x ∧ (∀ i, r (x i) = x (u i)) ∧ ∀ i ∈ T, x i = 0

def maps (x : I → A) (v : I → I → I) := ∀ i j, x (v i j) = x i + x j

def rows (v : I → I → I) (T : Finset I) : (I × I) ⊕ T → I → ℤ :=
  Sum.elim (fun ij k => delta (v ij.1 ij.2) k - delta ij.1 k - delta ij.2 k)
    (fun t => delta t.val)

omit [Fintype A] in
theorem clean_iff (u : I → I) (v : I → I → I) (T : Finset I) (x : I → A) :
    clean r u (fun z => maps z v) T x ↔ solves r u (rows v T) x := by
  have e (i j : I) : dot (rows v T (.inl (i,j))) x = x (v i j) - x i - x j := by
    simp only [rows,Sum.elim_inl,dot,sub_smul,sum_sub_distrib]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (delta_dot _ x) (delta_dot _ x)) (delta_dot _ x)
  simp only [clean,maps,solves,Sum.forall,Prod.forall,Subtype.forall,e]
  have d (i : I) (h : i ∈ T) : dot (rows v T (.inr ⟨i,h⟩)) x = x i := delta_dot i x
  simp only [d,sub_eq_iff_eq_add']
  grind [add_comm]

theorem clean_count (hr : Bijective r) (hs : Bijective s) (hc : Nat.card A = Nat.card B)
    (h : sameTests r s) (u : I → I) (v : I → I → I) (T : Finset I) :
    Nat.card {x // clean r u (fun z => maps z v) T x} =
    Nat.card {x // clean s u (fun z => maps z v) T x} := by
  obtain ⟨m,hm,em⟩ := periodic hr
  obtain ⟨n,hn,en⟩ := periodic hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hm hn).ne'
  change m*n = k+1 at hk
  have a : (⇑r)^[k+1] = id := by rw [← hk, iterate_mul,em,iterate_id]
  have b : (⇑s)^[k+1] = id := by rw [← hk, mul_comm,iterate_mul,en,iterate_id]
  have e := h _ (program k u (rows v T))
  rw [test_program r _ _ _ a,test_program s _ _ _ b,Nat.card_fun,Nat.card_fun,hc] at e
  simp only [clean_iff]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) e

def filtered (u : I → I) (v : I → I → I) (T S : Finset I) :=
  univ.filter (fun x : I → A => clean r u (fun z => maps z v) T x ∧ ∀ i ∈ S, x i ≠ 0)

theorem peel (u : I → I) (v : I → I → I) (T S : Finset I) (i : I) :
    (filtered r u v T (insert i S)).card + (filtered r u v (insert i T) S).card =
    (filtered r u v T S).card := by
  have d : Disjoint (filtered r u v T (insert i S)) (filtered r u v (insert i T) S) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h1).2.2 i (mem_insert_self _ _) ((mem_filter.mp h2).2.1.2.2 i (mem_insert_self _ _))
  rw [← card_union_of_disjoint d]
  congr 1; ext; simp only [mem_union,filtered,mem_filter,clean,mem_insert]; grind

theorem reconstruct (hr : Bijective r) (hs : Bijective s) (hc : Nat.card A = Nat.card B)
    (h : sameTests r s) : same r s := by
  have e (S T : Finset A) :
      (filtered r r (· + ·) T S).card = (filtered s r (· + ·) T S).card := by
    induction S using Finset.induction_on generalizing T with
    | empty =>
      simpa [filtered,Nat.card_eq_fintype_card,Fintype.card_subtype] using
        clean_count r s hr hs hc h r (· + ·) T
    | @insert i S hi ih =>
      have a := peel r r (· + ·) T S i
      rw [ih,ih] at a
      exact Nat.add_right_cancel (a.trans (peel s r (· + ·) T S i).symm)
  have d : id ∈ filtered r r (· + ·) ∅ (univ.erase 0) := by
    simp [filtered,clean,maps]
  obtain ⟨x,hx⟩ := card_pos.mp ((e (univ.erase 0) ∅) ▸ card_pos.mpr ⟨_,d⟩ :
    0 < (filtered s r (· + ·) ∅ (univ.erase 0)).card)
  simp [filtered,clean,maps] at hx
  let f : A →+ B := AddMonoidHom.mk' x hx.1.1
  have hf : Injective f := by
    intro a b hab
    by_contra hn
    exact hx.2 (a-b) (sub_ne_zero.mpr hn) (show f (a-b) = 0 by rw [map_sub, hab, sub_self])
  exact ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using hc⟩),
    fun a => (hx.1.2 a).symm⟩
end Alexander
