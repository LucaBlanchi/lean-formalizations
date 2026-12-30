module

public import Proofs.OrdinaryComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M N Q : Type} [Group G] [Group D] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  {p : G →* D} {n : ℕ} {f : Raw G M}

def Regular (n : ℕ) (f : Raw G M) := Pure n f ∧ Invariant f ∧ f [] = 0

def ConeIso (p : G →* D) (M : Type) [AddCommGroup M] :=
  ∀ n : ℕ, ∀ (f : Raw G M) (g : Raw D M), Regular n f → Cycle n g → d f = res p g →
    ∃ (a : Raw G M) (b : Raw D M),
      Regular (n-1) a ∧ Regular n b ∧ d b = g ∧ d a = f - res p b

lemma Regular.zero : Regular n (0:Raw G M) := ⟨Pure.zero,fun _ => rfl,rfl⟩
lemma Regular.vanish (h : Regular 0 f) : f = 0 := by
  funext l; cases l with
  | nil => exact h.2.2
  | cons a l => exact h.1 _ (by simp)

lemma Regular.sub {g : Raw G M} (h : Regular n f) (k : Regular n g) : Regular n (f-g) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,by simp [h.2.2,k.2.2]⟩
lemma Regular.add {g : Raw G M} (h : Regular n f) (k : Regular n g) : Regular n (f+g) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,by simp [h.2.2,k.2.2]⟩
lemma Regular.der (h : Regular n f) : Regular (n+1) (d f) :=
  ⟨h.1.d,h.2.1.der,rfl⟩
lemma Regular.restr (h : Regular n f) (p : D →* G) : Regular n (res p f) :=
  ⟨h.1.res _,h.2.1.restr _,h.2.2⟩
lemma Regular.map (h : Regular n f) (u : M →+ N) : Regular n (post u f) := by
  refine ⟨fun l hl => by rw [post_app,h.1 l hl,map_zero],?_,by rw [post_app,h.2.2,map_zero]⟩
  intro a; change res (a * ·) (post u f) = _
  rw [← post_res,h.2.1.eq]
lemma Cycle.regular (h : Cycle n f) : Regular (n+1) f :=
  ⟨h.1,h.2.1,h.1 _ (by simp)⟩
lemma Regular.cyc (h : Regular (n+1) f) (e : d f = 0) : Cycle n f := ⟨h.1,h.2.1,e⟩

lemma ordinary_cone (h : OrdinaryComparison p M) : ConeIso p M := by
  intro n f g hf hg he
  obtain ⟨b,hb,hb',h0,hb''⟩ := (h n).2 g hg ⟨f,hf.1,hf.2.1,hf.2.2,he⟩
  change d b = g at hb''
  have hu : Regular n b := ⟨hb,hb',h0⟩
  cases n with
  | zero =>
    exact ⟨0,b,Regular.zero,hu,hb'',by rw [hf.vanish,hu.vanish,map_zero,map_zero,sub_zero]⟩
  | succ n =>
    have hk := (hf.sub (hu.restr p)).cyc (by rw [map_sub,he,← hb'',res_d,sub_self])
    obtain ⟨c,hc,a,ha,ha',ha0,ha''⟩ := (h n).1 _ hk
    refine ⟨a,b+c,⟨ha,ha',ha0⟩,hu.add hc.regular,by rw [map_add,hb'',hc.eq,add_zero],?_⟩
    rw [map_add,← sub_sub]; exact ha''

lemma cone_ordinary (h : ConeIso p M) : OrdinaryComparison p M := by
  intro n
  constructor
  · intro f hf
    obtain ⟨a,b,ha,hb,hb',ha'⟩ := h (n+1) f 0 hf.regular ⟨Pure.zero,fun _ => rfl,dx_zero⟩
      (by rw [hf.eq,map_zero])
    exact ⟨b,hb.cyc hb',a,ha.1,ha.2.1,ha.2.2,ha'⟩
  rintro g hg ⟨f,hf,hi,h0,he⟩
  obtain ⟨_,b,_,hb,hb',_⟩ := h n f g ⟨hf,hi,h0⟩ hg he
  exact ⟨b,hb.1,hb.2.1,hb.2.2,hb'⟩

end ProfiniteFibres.Ordinary
