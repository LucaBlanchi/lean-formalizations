module

public import Proofs.Compose

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]

open Port

lemma half (x : ℤ) (n : ℕ) : (2 : ℤ)^n = 2*x ↔ ∃ k : ℕ, n = k+1 ∧ 2^k = x := by
  constructor
  · intro h
    cases n with
    | zero => rw [pow_zero] at h; omega
    | succ k =>
      rw [pow_succ'] at h
      exact ⟨k,rfl,mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h⟩
  rintro ⟨k,rfl,rfl⟩
  exact pow_succ' _ _

lemma mark_twice (p : ℕ × X → Prop) (x : ℤ) (y : Raw X) :
    mark p (2*x,y) ↔ mark (fun a : ℕ × X => p (a.1+1,a.2)) (x,y) := by
  rw [mark_prod,mark_prod]
  constructor
  · rintro ⟨n,h,hp⟩
    obtain ⟨k,rfl,rfl⟩ := (half _ _).mp h
    exact ⟨k,rfl,hp⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨k+1,pow_succ' (2:ℤ) k,h⟩

lemma mark_one (p : ℕ × X → Prop) (x : Raw X) :
    mark p ((1 : ℤ),x) ↔ mark (fun a => p (0,a)) x := by
  rw [mark_prod]
  constructor
  · rintro ⟨n,h,hp⟩
    have e : n = 0 := inj (h.trans (pow_zero (2:ℤ)).symm)
    rwa [e] at hp
  exact fun hp => ⟨0,pow_zero (2:ℤ),hp⟩

lemma Runs.loop {f : X → X} (hf : Runs f) :
    Runs (fun a : ℕ × X => f^[a.1] a.2) := by
  obtain ⟨d,hd,ed⟩ := hf.carry ℕ
  let L := left (ℤ × Raw X) d.B
  let R := right (ℤ × Raw X) d.B
  let T := Port.twice.prod (Port.id (Raw X))
  let w₀ : Wire ((ℤ × Raw X) × d.B × ℤ) := ⟨ℤ × Raw X,L.comp T,R.comp d.start⟩
  let w₁ : Wire ((ℤ × Raw X) × d.B × ℤ) := ⟨ℤ × Raw X,L,R.comp d.stop⟩
  let w := Sum.elim (fun i => (d.w i).map R) (fun b : Bool => if b then w₀ else w₁)
  let c : Diagram (ℕ × X) X := ⟨_,_,w,L,L.comp (cons (1:ℤ))⟩
  have inv (P : c.B → Prop) : c.Inv P ↔ d.Inv (fun y => P (R y)) ∧
      (∀ x y, P (L (2*x,y)) ↔ P (R (d.start (x,y)))) ∧
      (∀ x y, P (L (x,y)) ↔ P (R (d.stop (x,y)))) := by
    constructor
    · intro h
      refine ⟨fun i => (Wire.map_holds _ _ P).mp (h (.inl i)),fun x y => ?_,fun x y => ?_⟩
      · have hh : P ((L.comp T) (x,y)) ↔ P ((R.comp d.start) (x,y)) := h (.inr true) (x,y)
        rwa [comp_app,comp_app,show T (x,y) = (2*x,y) by simp [T]] at hh
      · have hh : P (L (x,y)) ↔ P ((R.comp d.stop) (x,y)) := h (.inr false) (x,y)
        rwa [comp_app] at hh
    · rintro ⟨h,h₀,h₁⟩ (i|(_|_))
      · exact (Wire.map_holds _ _ P).mpr (h i)
      · change ∀ v : ℤ × Raw X, P (L v) ↔ P ((R.comp d.stop) v)
        rintro ⟨x,y⟩
        rw [comp_app,h₁]
      · change ∀ v : ℤ × Raw X, P ((L.comp T) v) ↔ P ((R.comp d.start) v)
        rintro ⟨x,y⟩
        rw [comp_app,comp_app,show T (x,y) = (2*x,y) by simp [T],h₀]
  refine ⟨c,fun P hp => ?_,fun p => ?_⟩
  · obtain ⟨h,h₀,h₁⟩ := (inv P).mp hp
    rintro ⟨n,x⟩
    change P (L (2^n,pack x)) ↔ P ((L.comp (cons (1:ℤ))) (pack (f^[n] x)))
    rw [comp_app,cons_app]
    induction n generalizing x with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',Function.iterate_succ_apply,h₀]
      exact (hd _ h (n,x)).trans ((h₁ (2^n) (pack (f x))).symm.trans (ih _))
  let q (x : ℕ × X) := p (f^[x.1] x.2)
  obtain ⟨S,hS,h₀,h₁⟩ := ed q
  let P := paste (mark q) S
  have hl (x) : P (L x) ↔ mark q x := paste_left ..
  have hr (y) : P (R y) ↔ S y := paste_right ..
  refine ⟨P,(inv _).mpr ⟨?_,?_,?_⟩,hl,?_⟩
  · have e : (fun y => P (R y)) = S := funext fun _ => propext (hr _)
    rwa [e]
  · intro x y
    rw [hl,hr,h₀,mark_twice]
    rfl
  · intro x y
    rw [hl,hr,h₁]
  · intro x
    change P ((L.comp (cons (1:ℤ))) x) ↔ _
    rw [comp_app,cons_app,hl,mark_one]
    rfl

end ProfiniteFibres.Machine
