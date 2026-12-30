module

public import Proofs.PairRank

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}
namespace Relative

def coc (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    Submodule K (X _⦋d⦌ → K) where
  carrier := {a | Closed K a ∧ ∀ x ∈ A.obj _, a x = 0}
  zero_mem' := ⟨(cocycles K X d).zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨(cocycles K X d).add_mem ha.1 hb.1,
    fun x hx => by simp [ha.2 _ hx,hb.2 _ hx]⟩
  smul_mem' := fun r a ha => ⟨(cocycles K X d).smul_mem r ha.1,
    fun x hx => by simp [ha.2 _ hx]⟩

def exacts (K : Type v) [Field K] (A : X.Subcomplex) :
    (d : ℕ) → Submodule K (X _⦋d⦌ → K) := fun d => match d with
  | 0 => ⊥
  | d+1 => {
      carrier := {a | ∃ b : X _⦋d⦌ → K, (∀ x ∈ A.obj _, b x = 0) ∧ δ K b = a}
      zero_mem' := by refine ⟨0,fun _ _ => rfl,?_⟩; funext x; simp [δ]
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        refine ⟨a+b, fun x hx => by simp [ha _ hx,hb _ hx],?_⟩
        funext x; simp only [δ,Pi.add_apply,smul_add,sum_add_distrib]
      smul_mem' := by
        rintro r _ ⟨a,ha,rfl⟩
        refine ⟨r • a, fun x hx => by simp [ha _ hx],?_⟩
        funext x; simp only [δ,Pi.smul_apply,smul_comm _ r,smul_sum] }

def cob (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :=
  (exacts K A d).comap (coc K A d).subtype

abbrev Coh (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) := coc K A d ⧸ cob K A d

variable {A : X.Subcomplex}

theorem eval_closed (a : coc K A d) :
    relations K A d ≤ (Finsupp.linearCombination K a.val).ker := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,Finsupp.linearCombination_single,one_smul,a.property.2 _ hx]
  · rintro _ ⟨x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,boundary,map_sum]
    simp only [map_smul,Finsupp.linearCombination_single,one_smul]
    exact a.property.1 x

def onHom (a : coc K A d) : homology K A d →ₗ[K] K :=
  ((relations K A d).liftQ (Finsupp.linearCombination K a.val) (eval_closed a)).comp
    (homology K A d).subtype

theorem onHom_eval (a : coc K A d) (c : Chains K X d)
    (α : homology K A d) (hc : (relations K A d).mkQ c = α.val) :
    onHom a α = Finsupp.linearCombination K a.val c := by
  unfold onHom
  rw [LinearMap.comp_apply,Submodule.subtype_apply, ← hc]
  rfl

def kronecker (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    coc K A d →ₗ[K] (homology K A d →ₗ[K] K) where
  toFun := onHom
  map_add' a b := by
    ext x
    simp only [LinearMap.add_apply,onHom_eval _ _ x (represents A x).2,
      lc_eval, Submodule.coe_add,Pi.add_apply, smul_add,sum_add_distrib]
  map_smul' t a := by
    ext x
    simp only [RingHom.id_apply,LinearMap.smul_apply,onHom_eval _ _ x (represents A x).2,
      lc_eval, Submodule.coe_smul_of_tower,Pi.smul_apply, smul_comm _ t,smul_sum]

theorem surj (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    Function.Surjective (kronecker K A d) := by
  intro l
  obtain ⟨g,hg⟩ := l.exists_extend
  let a := fun x : X _⦋d⦌ => g (classOf K A x)
  have hc : Closed K a := by
    intro x
    simpa only [a,map_sum,map_smul,map_zero] using congrArg g (classOf_closed K A d x)
  have he : a ∈ coc K A d := ⟨hc,fun x hx => by simp [a,classOf_sub K A hx]⟩
  refine ⟨⟨a,he⟩,?_⟩
  rw [← hg]
  ext α
  obtain ⟨c,_,heq⟩ := Submodule.mem_map.mp α.property
  change onHom ⟨a,he⟩ α = g α.val
  rw [onHom_eval _ c α heq,← heq]
  change Finsupp.linearCombination K a c = _
  have hl : Finsupp.linearCombination K a = g.comp (relations K A d).mkQ := by
    apply Finsupp.lhom_ext'
    intro x
    ext
    simp [a,classOf]
  rw [hl]
  rfl


theorem ker_le (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    (kronecker K A d).ker ≤ cob K A d := by
  intro a ha
  have hc : cycles K A d ≤ (Finsupp.linearCombination K a.val).ker := by
    intro c h
    let x : homology K A d := ⟨_, Submodule.mem_map.mpr ⟨c,h,rfl⟩⟩
    exact LinearMap.mem_ker.mpr ((onHom_eval a c x rfl).symm.trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp ha) x))
  cases d with
  | zero =>
    apply (Submodule.mem_bot K).mpr
    change a.val = 0
    funext x
    have hh := LinearMap.mem_ker.mp (hc (show Finsupp.single x (1:K) ∈
      cycles K A 0 from Submodule.mem_top))
    simpa using hh
  | succ d =>
    let f := (subchains K A d).mkQ.comp
      (Finsupp.linearCombination K (boundary (X:=X) (n:=d) K))
    have h : f.ker ≤ (Finsupp.linearCombination K a.val).ker := by
      intro c hh
      apply hc
      rw [cycles, Submodule.mem_comap]
      exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hh)
    obtain ⟨t,ht⟩ := Absolute.factor f _ h
    refine ⟨fun x => t ((subchains K A d).mkQ (Finsupp.single x 1)),?_,?_⟩
    · intro x hx
      dsimp only
      rw [show (subchains K A d).mkQ (Finsupp.single x 1) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x,hx,rfl⟩),map_zero]
    · funext x
      simpa only [δ,Submodule.subtype_apply,f,LinearMap.comp_apply,Finsupp.linearCombination_single,
        one_smul,boundary,map_sum,map_smul] using ht (Finsupp.single x 1)

theorem le_ker (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    cob K A d ≤ (kronecker K A d).ker := by
  intro a ha
  cases d with
  | zero =>
    have hz : a.val = 0 := (Submodule.mem_bot K).mp ha
    rw [show a = 0 from Subtype.ext hz]
    exact zero_mem _
  | succ d =>
    obtain ⟨v,hv,he⟩ : ∃ v : X _⦋d⦌ → K, (∀ x ∈ A.obj _, v x = 0) ∧ δ K v = a.val := ha
    apply LinearMap.mem_ker.mpr
    ext x
    let c := representative A x
    have h := cycle_test A c (represents A x).1 v hv
    change onHom a x = 0
    rw [onHom_eval a c x (represents A x).2, lc_eval, ← he]
    exact h

theorem pairing (K : Type v) [Field K] (A : X.Subcomplex) (d : ℕ) :
    ∃ E : Coh K A d ≃ₗ[K] (homology K A d →ₗ[K] K),
      ∀ a : coc K A d, ∀ (c : Chains K X d) (x : homology K A d),
      (relations K A d).mkQ c = x.val →
      E ((cob K A d).mkQ a) x = Finsupp.linearCombination K a.val c := by
  let h := le_antisymm (le_ker K A d) (ker_le K A d)
  exact ⟨(Submodule.quotEquivOfEq _ _ h).trans
    ((kronecker K A d).quotKerEquivOfSurjective (surj K A d)), onHom_eval⟩



open Module

theorem cup_rank (A : X.Subcomplex) (α : homology K A m) (d : ℕ) (hd : d ≤ m) :
    ∃ B : Cohomology K X d →ₗ[K] (Coh K A (m-d) →ₗ[K] K),
      finrank K B.range = finrank K (capImage A α d) ∧
      ∀ (c : Chains K X m), (relations K A m).mkQ c = α.val →
      ∀ (a : cocycles K X d) (v : coc K A (m-d)),
      B ((coboundaries K X d).mkQ a) ((cob K A (m-d)).mkQ v) =
        ∑ j : c.support, (c j * a.val (front d j.val)) * v.val (back (m-d) j.val) := by
  obtain ⟨f,hf,_,_,hp⟩ := CapVolume.pairing A α d hd
  obtain ⟨E,hE⟩ := pairing K A (m-d)
  let B : Cohomology K X d →ₗ[K] (Coh K A (m-d) →ₗ[K] K) :=
    { toFun := fun a => (f a).comp E.toLinearMap
      map_add' := by intros;ext;simp
      map_smul' := by intros;ext;simp }
  have hk : B.ker = f.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro he
      ext l
      obtain ⟨v,rfl⟩ := E.surjective l
      exact DFunLike.congr_fun he v
    · intro he
      change (f x).comp _ = 0
      rw [he]
      rfl
  refine ⟨B,?_,?_⟩
  · rw [← hf]
    exact ((LinearMap.quotKerEquivRange B).symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivRange f))).finrank_eq
  · intro c hc a v
    have he : E ((cob K A (m-d)).mkQ v) = onHom v := by
      ext x
      rw [hE v _ x (represents A x).2,onHom_eval v _ x (represents A x).2]
    change f _ (E _) = _
    rw [he]
    let w := (relations K A (m-d)).liftQ _ (eval_closed v)
    have hw (x : X _⦋m-d⦌) : w (classOf K A x) = v.val x := by
      change Finsupp.linearCombination K v.val (Finsupp.single x 1) = _
      rw [Finsupp.linearCombination_single,one_smul]
    have hh := hp c hc a w
    simp only [hw] at hh
    exact hh


end Relative
end
end CapVolume
