module

public import Proofs.Apex

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M N Q : Type} [Group G] [Group D] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  {p : G →* D} {n : ℕ} {f : Raw G M}

lemma Regular.lift (h : Regular n f) (u : N →+ M) (hu : ∀ l, ∃ y, u y = f l) :
    ∃ b, Regular n b ∧ post u b = f := by
  let r (a : M) := if a = 0 then (0:N) else
    if h : ∃ y, u y = a then h.choose else 0
  have hz : r 0 = 0 := by simp [r]
  refine ⟨r ∘ f,⟨fun l hl => by rw [Function.comp_apply,h.1 l hl,hz],?_,
    by rw [Function.comp_apply,h.2.2,hz]⟩,?_⟩
  · intro a; funext l; exact congrArg r (congrFun (h.2.1 a) l)
  funext l; rw [post_app,Function.comp_apply]
  by_cases h : f l = 0
  · rw [h,hz,map_zero]
  simp only [r,ite_eq_right h,dite_eq_left (hu l)]
  exact (hu l).choose_spec
lemma Regular.der' (h : Regular (n-1) f) : Regular n (d f) := by
  cases n with
  | zero => rw [h.vanish,map_zero]; exact Regular.zero
  | succ n => exact h.der
lemma Regular.neg (h : Regular n f) : Regular n (-f) := by simpa using Regular.zero.sub h

variable (i : M →+ N) (q : N →+ Q)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : ∀ y, q y = 0 ↔ ∃ x, i x = y)

include he in
omit [Group G] in
lemma composite_zero (f : Raw G M) : post q (post i f) = 0 :=
  funext fun l => (he _).mpr ⟨f l,rfl⟩
include he in
lemma lift_exact {x : Raw G N} (h : Regular n x) (hx : post q x = 0) :
    ∃ f, Regular n f ∧ post i f = x :=
  h.lift i fun l => (he _).mp (congrFun hx l)
include hi in
omit [Group G] in
lemma post_inj : Function.Injective (post i : Raw G M →+ Raw G N) :=
  fun _ _ h => funext fun l => hi (congrFun h l)

include hq in
lemma clean_pair (hc : ConeIso p Q)
    (x : Raw G N) (y : Raw D N) (hx : Regular n x) (hy : Regular (n+1) y)
    (hy' : d (post q y) = 0) (hx' : d (post q x) = - res p (post q y)) :
    ∃ a b, Regular n a ∧ Regular (n+1) b ∧ post q a = 0 ∧ post q b = 0 ∧
      d b = d y ∧ d a + res p b = d x + res p y := by
  obtain ⟨c,t,hc,ht,ht',hc'⟩ := hc n _ _ (hx.map q).neg ((hy.map q).cyc hy')
    (by rw [map_neg,hx',neg_neg])
  obtain ⟨C,hC,eC⟩ := hc.lift q (fun _ => hq _)
  obtain ⟨T,hT,eT⟩ := ht.lift q (fun _ => hq _)
  refine ⟨x + res p T + d C,y - d T,(hx.add (hT.restr p)).add hC.der',
    hy.sub hT.der,?_,?_,?_,?_⟩
  · rw [map_add,map_add,post_res,post_d,eT,eC,hc']; abel
  · rw [map_sub,post_d,eT,ht',sub_self]
  · rw [map_sub,dd,sub_zero]
  rw [map_add,map_add,map_sub,dd,res_d]; abel

end ProfiniteFibres.Ordinary
