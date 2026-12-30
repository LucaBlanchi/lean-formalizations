module

public import Proofs.InvariantMean
public import Proofs.Bar

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] {N : Subgroup G} (M : Mean N)
variable {f g : C G} {n : ℕ} {a b : ℝ}

def smooth (f : C G) : C G
  | [] => f []
  | x::l => M.eval (fun y => smooth (tailAt f (x*y.val)) l)

def prism (f : C G) : C G
  | [] => 0
  | x::l => smooth M (tailAt f x) (x::l) - prism (tailAt f x) l

lemma HasBound.smooth (h : HasBound f n a) : HasBound (smooth M f) n a := by
  intro l
  induction l generalizing f n with
  | nil => exact h _
  | cons x l ih =>
    rintro rfl
    exact M.bound _ _ (fun y => ih (h.head (x*y.val)) rfl)

lemma Good.smooth (h : Good f) : Good (smooth M f) := by
  intro n
  obtain ⟨_,hc⟩ := h n
  exact ⟨_,hc.smooth M⟩

lemma HasBound.prism (h : HasBound f (n+1) a) : HasBound (prism M f) n (n*a) := by
  intro l
  induction l generalizing f n with
  | nil => rintro rfl; simp [ProfiniteFibres.Bounded.prism]
  | cons x l ih =>
    rintro rfl
    rw [ProfiniteFibres.Bounded.prism]
    apply (abs_sub _ _).trans
    apply (add_le_add ((h.head x).smooth M _ rfl) (ih (h.head x) rfl)).trans
    simp [add_mul,add_comm]

lemma Good.prism (h : Good f) : Good (prism M f) := by
  intro n
  obtain ⟨_,hc⟩ := h (n+1)
  exact ⟨_,hc.prism M⟩

lemma smooth_sub (hf : Good f) (hg : Good g) :
    smooth M (f-g) = smooth M f - smooth M g := by
  funext l
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨c,hc⟩ := hf (l.length+1)
    obtain ⟨d,hd⟩ := hg (l.length+1)
    rw [Pi.sub_apply,smooth,smooth,smooth]
    simp only [head_sub,ih (hf.head _) (hg.head _),Pi.sub_apply]
    exact M.sub _ _ c d (fun y => (hc.head (x*y.val)).smooth M l rfl)
      (fun y => (hd.head (x*y.val)).smooth M l rfl)

lemma prism_sub (hf : Good f) (hg : Good g) :
    prism M (f-g) = prism M f - prism M g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    rw [Pi.sub_apply,prism,prism,prism,head_sub,smooth_sub M (hf.head _) (hg.head _),
      Pi.sub_apply,ih (hf.head _) (hg.head _),Pi.sub_apply]
    ring

end ProfiniteFibres.Bounded
