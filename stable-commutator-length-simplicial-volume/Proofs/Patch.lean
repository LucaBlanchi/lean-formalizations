module
public import Proofs.Assembly
public import Mathlib.Order.Interval.Set.IsoIoo
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set


variable {a b x y : ℝ}

theorem extendI (hb : b ≤ a+1) (p : Ioo a b ≃o Ioo a b) :
    ∃ f : U, On (band a b) f ∧ ∀ x : Ioo a b, act f x = p x := by
  let loc (x : ℝ) (n : ℤ) := x-n ∈ Ioo a b
  let F (x : ℝ) := if h : ∃ n, loc x n then
    (p ⟨x-h.choose,h.choose_spec⟩).val + h.choose else x
  have uniq {x : ℝ} {m n : ℤ} (hm : loc x m) (hn : loc x n) : m = n := by
    obtain ⟨l,r⟩ := hm
    obtain ⟨u,v⟩ := hn
    rcases lt_trichotomy m n with h|h|h
    · linarith [show (m:ℝ)+1 ≤ n by exact_mod_cast (show m+1 ≤ n by omega)]
    · exact h
    · linarith [show (n:ℝ)+1 ≤ m by exact_mod_cast (show n+1 ≤ m by omega)]
  have eq (z : Ioo a b) (n : ℤ) : F (z+n) = (p z).val+n := by
    have H : loc ((z:ℝ)+n) n := by unfold loc; rw [add_sub_cancel_right];exact z.property
    have h : ∃ i, loc ((z:ℝ)+n) i := ⟨_,H⟩
    unfold F
    rw [dite_eq_left h]
    congr 1
    · apply congrArg Subtype.val
      apply congrArg p
      apply Subtype.ext
      simp only [uniq h.choose_spec H,add_sub_cancel_right]
    · rw [uniq h.choose_spec H]
  have no (x : ℝ) (h : ¬∃ n, loc x n) : F x = x := dite_eq_right h
  have alt (x : ℝ) : (¬∃ n, loc x n) ∨ ∃ (z : Ioo a b) (n : ℤ), x = (z:ℝ)+n := by
    by_cases h : ∃ n, loc x n
    · obtain ⟨n,hn⟩ := h
      exact .inr ⟨⟨_,hn⟩,n,(sub_add_cancel x (n:ℝ)).symm⟩
    exact .inl h
  have mono : StrictMono F := by
    intro x y he
    rcases alt x with hx|⟨z,m,rfl⟩ <;> rcases alt y with hy|⟨w,n,rfl⟩
    · rwa [no x hx,no y hy]
    · rw [no x hx,eq]
      have h : x ≤ a+n := by
        by_contra! h
        exact hx ⟨n,by constructor <;> linarith [w.property.2]⟩
      linarith [(p w).property.1]
    · rw [no y hy,eq]
      have h : b+m ≤ y := by
        by_contra! h
        exact hy ⟨m,by constructor <;> linarith [z.property.1]⟩
      linarith [(p z).property.2]
    · rw [eq,eq]
      rcases lt_trichotomy m n with h|h|h
      · linarith [(p z).property.2,(p w).property.1,
          show (m:ℝ)+1 ≤ n by exact_mod_cast (show m+1 ≤ n by omega)]
      · subst n
        exact add_lt_add_left (show (p z).val < (p w).val from p.strictMono
          (show z.val < w.val by linarith)) _
      · linarith [w.property.2,z.property.1,
          show (n:ℝ)+1 ≤ m by exact_mod_cast (show n+1 ≤ m by omega)]
  have sur : Surjective F := by
    intro x
    rcases alt x with h|⟨z,n,rfl⟩
    · exact ⟨x,no x h⟩
    exact ⟨(p.symm z).val+n,by rw [eq,p.apply_symm_apply]⟩
  have per (x : ℝ) : F (x+1) = F x + 1 := by
    rcases alt x with h|⟨z,n,rfl⟩
    · rw [no x h,no _]
      rintro ⟨n,h1,h2⟩
      apply h;refine ⟨n-1,?_⟩;unfold loc;push_cast;constructor <;> linarith
    rw [eq,show (z:ℝ)+n+1=z+((n+1:ℤ):ℝ) by push_cast;ring,eq]
    push_cast;ring
  obtain ⟨g,hg⟩ := fabricate F mono sur per
  refine ⟨g,?_,?_⟩
  · intro x hn
    rw [hg,no]
    rintro ⟨n,h1,h2⟩
    exact hn ⟨n,by linarith,by linarith⟩
  · intro z
    rw [hg];simpa using eq z 0

def intervalIso (h : a < b) : Ioo a b ≃o ℝ := by
  let f (z : Ioo a b) : Ioo (-1:ℝ) 1 :=
    ⟨(2*z.val-a-b)/(b-a), by
      have hh := sub_pos.mpr h
      rw [mem_Ioo,lt_div_iff₀ hh,div_lt_iff₀ hh]
      constructor <;> linarith [z.property.1,z.property.2]⟩
  have hf : StrictMono f := by
    intro z w hz
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr
      (by linarith [show z.val < w.val from hz])
  have hs : Surjective f := by
    intro z
    have hz := mul_lt_mul_of_pos_right z.property.1 (sub_pos.mpr h)
    have hw := mul_lt_mul_of_pos_right z.property.2 (sub_pos.mpr h)
    refine ⟨⟨(a+b+z.val*(b-a))/2,by constructor <;> linarith⟩,?_⟩
    apply Subtype.ext
    dsimp [f]
    rw [div_eq_iff (sub_ne_zero.mpr h.ne')]
    ring
  exact (hf.orderIsoOfSurjective f hs).trans (orderIsoIooNegOneOne ℝ).symm

theorem bump (hb : b ≤ a+1) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    ∃ f : U, On (band a b) f ∧ act f x=y := by
  let e := intervalIso (hx.1.trans hx.2)
  let X : Ioo a b := ⟨x,hx⟩
  let Y : Ioo a b := ⟨y,hy⟩
  let p := (e.trans (OrderIso.addRight (e Y-e X))).trans e.symm
  obtain ⟨f,hf,h⟩ := extendI hb p
  have he : p X = Y := by simp [p]
  exact ⟨f,hf,(h X).trans (congrArg Subtype.val he)⟩

theorem cut (hb : b ≤ a+1) {g : U} (hl : act g a=a) (hu : act g b=b) :
    ∃ f : U, On (band a b) f ∧ ∀ x ∈ band a b, act f x = act g x := by
  let p (x : Ioo a b) : Ioo a b :=
    ⟨act g x,by simpa [hl,hu] using And.intro (inc g x.property.1) (inc g x.property.2)⟩
  have hp : StrictMono p := fun _ _ h => inc g h
  have hs : Surjective p := by
    intro y
    refine ⟨⟨act g⁻¹ y,?a⟩,Subtype.ext (act_inv g _)⟩
    case a =>
      constructor
      · apply (inc g).lt_iff_lt.mp;rw [hl,act_inv];exact y.property.1
      · apply (inc g).lt_iff_lt.mp;rw [hu,act_inv];exact y.property.2
  obtain ⟨f,hf,h⟩ := extendI hb (hp.orderIsoOfSurjective p hs)
  refine ⟨f,hf,?_⟩
  rintro x ⟨n,h1,h2⟩
  have e : act f (x-n) = act g (x-n) := h ⟨_,by constructor <;> linarith⟩
  calc
    _ = act f (x-n+n) := by rw [sub_add_cancel]
    _ = _ := by rw [act_add,e,← act_add,sub_add_cancel]

end DiagonalAmalgam.Rot
end
