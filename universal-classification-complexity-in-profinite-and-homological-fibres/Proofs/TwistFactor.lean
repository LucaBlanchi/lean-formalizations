module

public import Proofs.CoeffPlan
public import Proofs.CoeffCompare

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
def Linked {G H D E M : Type} [Group G] [Group H] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (p' : H →* D) (s : G →* E) (s' : H →* E) (u : E →* D)
    (W : Subgroup D) (U : Subgroup H) (ρ : Act U M) :=
  ∃ (r : U →* W) (t : U →* W.comap u) (l : W.comap p →* W.comap u) (θ : Act W M),
    (∀ x, (r x).val = p' x.val) ∧ (∀ x, (t x).val = s' x.val) ∧
    (∀ x, (l x).val = s x.val) ∧ Function.Surjective r ∧ Function.Surjective t ∧
    Function.Surjective l ∧ ρ = θ.comp r ∧
    Stable r t (over u W) ρ ∧ Stable (over p W) l (over u W) (θ.comp (over p W)) ∧
    StableChains r (over u W) θ ∧ StableChains (over p W) (over u W) θ
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}

lemma action_factor {p : G →* D} {ρ : Act G M} (hp : Function.Surjective p) (ht : Triv p ρ) :
    ∃ θ : Act D M, ρ = θ.comp p := by
  choose f hf using hp
  let θ : Act D M := {
    toFun := fun x => ρ (f x)
    map_one' := (ht.same (f 1) 1 (by rw [hf,map_one])).trans (map_one ρ)
    map_mul' := fun x y => (ht.same _ (f x * f y) (by rw [hf,map_mul,hf,hf])).trans (map_mul ρ _ _) }
  exact ⟨θ,MonoidHom.ext fun x => ht.same x _ (hf _).symm⟩

lemma restrict_levels {p : Ext α →* D} {s : Ext α →* E} (hp : Ambient p m)
    (hs : Ambient s n) (hu : ∀ x, u (s x) = p x)
    (W : Subgroup D) (hl : U = W.comap p) :
    ∃ (r : U →* W) (t : U →* W.comap u),
      (∀ x, (r x).val = p x.val) ∧ (∀ x, (t x).val = s x.val) ∧
      Level U r m ∧ Level U t n ∧ Refines r t (over u W) := by
  subst U
  let t := (s.comp (W.comap p).subtype).codRestrict (W.comap u)
    (fun x => show u (s x) ∈ W from by rw [hu]; exact x.property)
  have he : Function.Surjective t := by
    intro x; obtain ⟨g,hg⟩ := hs.1 x.val
    refine ⟨⟨g,show p g ∈ W from ?_⟩,Subtype.ext hg⟩
    rw [← hu,hg]; exact x.property
  exact ⟨over p W,t,fun _ => rfl,fun _ => rfl,hp.sub W,⟨he,fun x => by
    rw [← Subtype.val_inj]; exact hs.2 _⟩,he,fun x => Subtype.ext (hu x.val)⟩

variable {β : B →* MulAut A} {b : B ≃* B}

lemma linked [IsMulTorsionFree A] (h : Localized j)
    (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (hfix : b w = w) (bm : ChangeMod β α m b) (bn : ChangeMod β α n b)
    {u : (Ext α ⧸ fibreMod α n) →* (Ext α ⧸ fibreMod α m)}
    (hu : ∀ x, u (reduce α n x) = reduce α m x) (W : Subgroup (Ext α ⧸ fibreMod α m))
    (hl : U = W.comap (reduce α m)) (ht : Kills ρ N)
    (hr : Pair ρ hU w N m ∧ Plan (dual ρ Circle) hU w 5 N m)
    (hr' : Pair ρ hU w m n ∧ Plan (dual ρ Circle) hU w 5 m n) :
    Linked (substitute bm) (reduce α m) (substitute bn) (reduce α n) u W U ρ := by
  obtain ⟨r,t,er,et,hrm,htn,hu'⟩ :=
    restrict_levels (ambient_reduce α m) (ambient_reduce α n) hu W hl
  obtain ⟨θ,hθ⟩ := action_factor hrm.1 (ht.triv hrm hr.1.dvd)
  let V := W.comap (substitute bm)
  have hV := change_wide hU bm W hl
  let τ : Act V M := θ.comp (over (substitute bm) W)
  have hh (x : V) (y : U) (hy : change β α b x.val = y.val) : τ x = ρ y := by
    rw [hθ]; apply congrArg θ; apply Subtype.ext; rw [er,← hy]; rfl
  have he : Agrees ρ hU τ hV w := by
    constructor
    · intro x
      have hy : change β α b x.val ∈ U := by rw [hl]; exact x.property
      exact ⟨⟨_,hy⟩,hh x _ rfl⟩
    apply hh
    change change β α b (inr w ^ N) = inr w ^ N
    rw [← map_pow,← map_pow]
    apply SemidirectProduct.ext
    · rfl
    change b (w^N) = w^N
    rw [map_pow,hfix]
  have hτ : Kills τ N := by
    intro x hx
    have hy : change β α b x.val ∈ fibreMod α N := by
      rw [fibreMod_mem] at hx ⊢
      exact ⟨by simp [change,hx.1],hx.2⟩
    exact (hh x ⟨_,hU.1 hy⟩ rfl).trans (ht _ hy)
  obtain ⟨a,l,ea,el,ham,hln,hul⟩ := restrict_levels (ambient_substitute bm) (ambient_substitute bn)
    (fun x => hu (change β α b x)) W rfl
  have ha' : a = over (substitute bm) W := MonoidHom.ext (fun x => Subtype.ext (ea x))
  subst a
  refine ⟨r,t,l,θ,er,et,el,hrm.1,htn.1,hln.1,hθ,
    stability h hw ha ht ⟨fun x => ⟨x,rfl⟩,rfl⟩ hr.1 hr'.1 hrm htn hu',
    stability h hw hb hτ he hr.1 hr'.1 ham hln hul,?_,
    duality ham.1 hul (dual_stable h hw hb hτ he hr.2 hr'.2 ham hln hul)⟩
  apply duality hrm.1 hu'
  rw [← hθ]
  exact dual_stable h hw ha ht ⟨fun x => ⟨x,rfl⟩,rfl⟩ hr.2 hr'.2 hrm htn hu'

end ProfiniteFibres.Ordinary.Twisted
