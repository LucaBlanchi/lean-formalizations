module

public import Proofs.Smooth

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] {N : Subgroup G} (M : Mean N)
variable {f g : C G} {n : ℕ} {a b : ℝ}

lemma mean_diff (f : N → C G) (l : List G) (h : ∀ n, ∃ c, ∀ y, HasBound (f y) n c) :
    M.eval (fun y => diff (f y) l) = diff (fun l => M.eval (fun y => f y l)) l := by
  induction l generalizing f with
  | nil => exact M.const 0
  | cons z l ih =>
    obtain ⟨c,hc⟩ := h l.length
    have hg : ∃ d, ∀ y, |diff (tailAt (f y) z) l| ≤ d := by
      cases l with
      | nil => exact ⟨0,fun _ => by simp [diff]⟩
      | cons w l => exact ⟨_,fun y => ((hc y).head z).diff _ rfl⟩
    obtain ⟨d,hd⟩ := hg
    simp only [diff]
    rw [M.sub _ _ c d (fun y => hc y l rfl) hd,ih (fun y => tailAt (f y) z) (by
      intro n
      obtain ⟨a,ha⟩ := h (n+1)
      exact ⟨a,fun y => (ha y).head z⟩)]
    rfl

lemma smooth_diff (h : Good f) : smooth M (diff f) = diff (smooth M f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [smooth,diff]
    simp only [head_diff,smooth_sub M h (h.head _).diff,Pi.sub_apply,ih (h.head _)]
    let g (y : N) := diff (smooth M (tailAt f (x*y.val))) l
    have hg : ∃ c, ∀ y, |g y| ≤ c := by
      cases l with
      | nil => exact ⟨0,fun _ => by simp [g,diff]⟩
      | cons z l =>
        obtain ⟨a,ha⟩ := h (l.length+1)
        exact ⟨_,fun y => ((ha.head _).smooth M).diff _ rfl⟩
    obtain ⟨c,hc⟩ := hg
    rw [M.sub (fun _ => smooth M f l) g _ c (fun _ => le_rfl) hc,M.const]
    congr 1
    apply mean_diff M (fun y => smooth M (tailAt f (x*y.val))) l
    intro n
    obtain ⟨a,ha⟩ := h (n+1)
    exact ⟨a,fun y => (ha.head _).smooth M⟩

lemma head_prism (f : C G) (x : G) :
    tailAt (prism M f) x = tailAt (smooth M (tailAt f x)) x - prism M (tailAt f x) := rfl

lemma prism_identity (h : Good f) : diff (prism M f) + prism M (diff f) = smooth M f - f := by
  funext l
  induction l generalizing f with
  | nil => simp [diff,prism,smooth]
  | cons x l ih =>
    rw [Pi.add_apply,Pi.sub_apply,diff,prism,head_diff,head_prism,diff_sub,
      smooth_sub M h (h.head _).diff,prism_sub M h (h.head _).diff,
      Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,smooth_diff M (h.head _),diff]
    specialize ih (h.head x)
    rw [Pi.add_apply,Pi.sub_apply] at ih
    rw [show f (x::l) = tailAt f x l from rfl]
    linarith

end ProfiniteFibres.Bounded
