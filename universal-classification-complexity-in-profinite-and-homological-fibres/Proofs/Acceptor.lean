module

public import Proofs.Compiler

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical

open Tape Port

/-- An equivalence on inputs will be encoded by a seed and finitely many
affine wires. The predicate `label` is a certificate for non-connectivity. -/
structure Acceptor (E : ℕ → ℕ → Prop) where
  B : Type
  [add : AddCommGroup B]
  [grid : Grid B]
  ι : Type
  [fin : Finite ι]
  w : ι → Wire B
  seed : B
  input : Port (ℤ × ℤ) B
  path : ∀ P : B → Prop, (∀ i, (w i).Holds P) → P seed → ∀ i j, E i j → P (input (2^i,2^j))
  label : B → Prop
  inv : ∀ i, (w i).Holds label
  yes : label seed
  exactness : ∀ a, label (input a) ↔ mark (fun x : ℕ × ℕ => E x.1 x.2) a

attribute [instance] Acceptor.add Acceptor.grid Acceptor.fin

lemma accept {E : ℕ → ℕ → Prop} {F : Args → ℕ} (h : Primrec F)
    (test : ∀ i j, E i j ↔ ∃ k, F (k,i,j) = 0) : Nonempty (Acceptor E) := by
  obtain ⟨d,hd,ed⟩ := (triple h).join (ident Args)
  obtain ⟨e,he,ee⟩ := triple (Primrec.const 0)
  let L := left d.B e.B
  let R := right d.B e.B
  let src : Port (ℤ × ℤ × ℤ) (d.B × e.B × ℤ) := L.comp d.start
  let dst := L.comp d.stop
  let T := Port.twice.prod (Port.id (ℤ × ℤ))
  let s := Port.cons (A := ℤ × ℤ) (1:ℤ)
  let a := Port.cons (A := Raw Args) (1:ℤ)
  let b₀ : Wire (d.B × e.B × ℤ) := ⟨Raw Args,src,src.comp T⟩
  let b₁ : Wire (d.B × e.B × ℤ) := ⟨Raw Args,dst.comp a,R.comp e.start⟩
  let w := Sum.elim (fun i => (d.w i).map L)
    (Sum.elim (fun i => (e.w i).map R) (fun b : Bool => if b then b₀ else b₁))
  let q (x : ℕ × Args) := x.1 = 0 ∨ E x.2.2.1 x.2.2.2
  obtain ⟨u,hu,lu,ru⟩ := ed q
  obtain ⟨v,hv,lv,rv⟩ := ee (fun _ => True)
  let P := paste u v
  have hl (x) : P (L x) ↔ u x := paste_left ..
  have hr (y) : P (R y) ↔ v y := paste_right ..
  have hs (x) : P (src x) ↔ mark (fun z : Args => E z.2.1 z.2.2) x := by
    unfold src
    rw [comp_app,hl,lu]
    have eq (z : Args) : q (F z,z) ↔ E z.2.1 z.2.2 :=
      ⟨fun h => h.elim (fun h => (test _ _).mpr ⟨z.1,h⟩) _root_.id,Or.inr⟩
    exact exists_congr fun z => and_congr_right (fun _ => eq z)
  refine ⟨⟨_,_,w,R (e.stop (pack 0)),src.comp s,?_,P,?_,?_,?_⟩⟩
  · intro U hU hseed i j hij
    obtain ⟨k,hk⟩ := (test i j).mp hij
    have hu' : d.Inv (fun x => U (L x)) := fun i =>
      (Wire.map_holds _ _ U).mp (hU (.inl i))
    have hv' : e.Inv (fun y => U (R y)) := fun i =>
      (Wire.map_holds _ _ U).mp (hU (.inr (.inl i)))
    let z : Args := (k,i,j)
    have h₀ : U (src (pack z)) := by
      have h₁ : U ((dst.comp a) (pack z)) ↔ U ((R.comp e.start) (pack z)) :=
        hU (.inr (.inr false)) (pack z)
      have eq : pack (F z,z) = a (pack z) := by
        unfold a
        rw [show F z = 0 from hk,cons_app]
        exact Prod.ext (pow_zero (2:ℤ)) rfl
      unfold src
      rw [comp_app]
      apply (hd _ hu' z).mpr
      rw [eq]
      rw [comp_app,comp_app,comp_app] at h₁
      exact h₁.mpr ((he _ hv' z).mpr hseed)
    have chain (k : ℕ) : U (src ((2:ℤ)^k,2^i,2^j)) ↔ U (src (1,2^i,2^j)) := by
      induction k with
      | zero => rw [pow_zero]
      | succ k ih =>
        let y : ℤ × ℤ × ℤ := (2^k,2^i,2^j)
        have eq : U (src y) ↔ U ((src.comp T) y) := hU (.inr (.inr true)) y
        rw [comp_app src T,show T y = (2^(k+1),2^i,2^j) by simp [T,y,pow_succ']] at eq
        exact eq.symm.trans ih
    rw [comp_app,show s (2^i,2^j) = (1,2^i,2^j) from cons_app ..]
    exact (chain k).mp h₀
  · rintro (i|i|(_|_))
    · apply (Wire.map_holds (d.w i) L P).mpr
      intro x
      exact (hl _).trans ((hu i x).trans (hl _).symm)
    · apply (Wire.map_holds (e.w i) R P).mpr
      intro x
      exact (hr _).trans ((hv i x).trans (hr _).symm)
    · change ∀ x : Raw Args, P ((dst.comp a) x) ↔ P ((R.comp e.start) x)
      intro x
      unfold dst a
      rw [comp_app,comp_app,comp_app,hl,hr,ru,lv,cons_app,mark_one]
      exact exists_congr fun z => and_congr_right fun _ => iff_true_intro (Or.inl rfl)
    · change ∀ x : ℤ × ℤ × ℤ, P (src x) ↔ P ((src.comp T) x)
      rintro ⟨x,y⟩
      rw [comp_app src T,hs,hs,show T (x,y) = (2*x,y) by simp [T],mark_twice]
  · rw [hr,rv,mark_pack]
    trivial
  · intro x
    unfold s
    rw [comp_app,hs,cons_app,mark_one]

end ProfiniteFibres.Machine
