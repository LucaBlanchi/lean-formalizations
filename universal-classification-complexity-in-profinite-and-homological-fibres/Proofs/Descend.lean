module

public import Proofs.Inflation
public import Proofs.OrdinaryComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D : Type} [Group G] [Group D] {p : G →* D}
  {n : ℕ} {f : Raw G ℝ} {a : ℝ}

omit [Group G] in
lemma raw_eq (f : Raw G ℝ) : Bounded.diff f = d f := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [Bounded.diff,d_cons,ih]; rfl

lemma descend (h : Bounded.IsometricComparison p) (hf : Cycle n f)
    (hb : ∀ l, |f l| ≤ a) :
    ∃ b : Raw D ℝ, Cycle n b ∧ (∀ l, |b l| ≤ a) ∧ Exact n (pre p b - f) := by
  obtain ⟨_,_,_,_,_,_,_,P,L,hP,hbP,_,hL,hPi,hLi,_,hLs,hPd,hPL⟩ := h
  have good : Bounded.Good f := fun _ => ⟨a,fun _ _ => hb _⟩
  have hi : Bounded.Invariant ⊤ f := fun x _ => hf.2.1 _
  have ep : P 0 = 0 := hP 0
  have el : L 0 = 0 := by simpa using hLs _ _ good good
  have hd : Bounded.diff f = 0 := (raw_eq _).trans hf.eq
  refine ⟨P f,⟨?_,?_,?_⟩,fun l => hbP f l.length a (fun _ _ => hb _) l rfl,?_⟩
  · intro l hl
    have he := hbP f l.length 0 (fun x hx => by rw [hf.1 x (by omega),abs_zero]) l rfl
    exact abs_nonpos_iff.mp he
  · intro x
    exact hPi ⊤ f good (fun y _ => hf.2.1 y) x trivial
  · have he := hPd _ good
    rw [hd,ep,raw_eq] at he
    exact he.symm
  have he := hPL _ good
  rw [hd,el,add_zero,raw_eq] at he
  refine ⟨crop n (L f),pure_crop _ _,Invariant.crop (fun x => hLi ⊤ _ hi x trivial) _,
    by simp [crop,hL],?_⟩
  change d _ = _
  rw [crop_d,he]
  apply crop_self
  apply Pure.sub _ hf.1
  intro l hl
  have e := hbP f l.length 0 (fun x hx => by rw [hf.1 x (by omega),abs_zero]) (l.map p)
    (List.length_map _)
  exact abs_nonpos_iff.mp e

end ProfiniteFibres.Ordinary
