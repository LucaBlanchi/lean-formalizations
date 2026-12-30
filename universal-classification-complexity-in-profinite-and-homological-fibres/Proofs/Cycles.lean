module

public import Proofs.Prisms
public import Mathlib.Algebra.Group.Hom.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G H M : Type} [Group G] [Group H] [AddCommGroup M]
  {n : ℕ} {f g : Raw G M}
def Invariant (f : Raw G M) := ∀ a : G, pre (a * ·) f = f

def Cycle (n : ℕ) (f : Raw G M) := Pure (n+1) f ∧ Invariant f ∧ dx f = 0

def Exact (n : ℕ) (f : Raw G M) := ∃ g, Pure n g ∧ Invariant g ∧ g [] = 0 ∧ dx g = f

lemma Invariant.eq (h : Invariant f) (a : G) : res (a * ·) f = f := h a

lemma Invariant.sub (h : Invariant f) (k : Invariant g) : Invariant (f-g) := by
  intro a; change res (a * ·) (f-g) = _
  rw [map_sub,h.eq,k.eq]
lemma Invariant.add (h : Invariant f) (k : Invariant g) : Invariant (f+g) := by
  intro a; change res (a * ·) (f+g) = _
  rw [map_add,h.eq,k.eq]
lemma Invariant.smul (h : Invariant f) (m : ℕ) : Invariant (m • f) := by
  intro a; change res (a * ·) (m • f) = _
  rw [map_nsmul,h.eq]
lemma Invariant.der (h : Invariant f) : Invariant (d f) := by
  intro a; change res (a * ·) (d f) = _
  rw [res_d,h.eq]
lemma Invariant.restr (h : Invariant f) (p : H →* G) : Invariant (res p f) := by
  intro a; change res (a * ·) (res p f) = _
  rw [res_res,show p ∘ (a * ·) = (p a * ·) ∘ p from funext (fun x => map_mul p a x),
    ← res_res,h.eq]
lemma Cycle.eq (h : Cycle n f) : d f = 0 := h.2.2
lemma Cycle.sub (h : Cycle n f) (k : Cycle n g) : Cycle n (f-g) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,show d _ = _ by rw [map_sub,h.eq,k.eq,sub_zero]⟩
lemma Cycle.smul (h : Cycle n f) (m : ℕ) : Cycle n (m • f) :=
  ⟨h.1.smul m,h.2.1.smul m,show d _ = _ by rw [map_nsmul,h.eq,smul_zero]⟩
lemma Cycle.restr (h : Cycle n f) (p : H →* G) : Cycle n (res p f) :=
  ⟨h.1.res p,h.2.1.restr p,show d _ = _ by rw [← res_d,h.eq,map_zero]⟩

lemma Exact.zero : Exact n (0:Raw G M) := ⟨0,Pure.zero,fun _ => rfl,rfl,dx_zero⟩
lemma Exact.add (h : Exact n f) (k : Exact n g) : Exact n (f+g) := by
  obtain ⟨f,hf,hi,he,rfl⟩ := h
  obtain ⟨g,hg,hj,he',rfl⟩ := k
  exact ⟨f+g,hf.add hg,hi.add hj,by simp [he,he'],dx_add _ _⟩
lemma Exact.sub (h : Exact n f) (k : Exact n g) : Exact n (f-g) := by
  obtain ⟨f,hf,hi,he,rfl⟩ := h
  obtain ⟨g,hg,hj,he',rfl⟩ := k
  exact ⟨f-g,hf.sub hg,hi.sub hj,by simp [he,he'],map_sub d _ _⟩
lemma Exact.smul (h : Exact n f) (m : ℕ) : Exact n (m • f) := by
  obtain ⟨f,hf,hi,he,rfl⟩ := h
  exact ⟨_,hf.smul m,hi.smul m,by simp [he],map_nsmul d _ _⟩
lemma Exact.restr (h : Exact n f) (p : H →* G) : Exact n (res p f) := by
  obtain ⟨f,hf,hi,he,rfl⟩ := h
  exact ⟨_,hf.res p,hi.restr p,he,(res_d _ _).symm⟩
lemma Exact.trans {t : Raw G M} (h : Exact n (f-g)) (k : Exact n (g-t)) :
    Exact n (f-t) := by simpa using h.add k
lemma Exact.symm (h : Exact n (f-g)) : Exact n (g-f) := by simpa using Exact.zero.sub h

end ProfiniteFibres.Ordinary
