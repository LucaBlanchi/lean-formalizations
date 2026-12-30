module

public import Proofs.Local
public import Mathlib.Algebra.Group.Prod

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
variable {Q : Type} [Group Q] {A B C : Act Q} {m : ℕ}

def product (A B : Act Q) : Act Q :=
  create (A × B) (fun q x => (A.ρ q x.1,B.ρ q x.2))
    (fun _ => Prod.ext (one_apply ..) (one_apply ..))
    (fun _ _ _ => Prod.ext (mul_apply ..) (mul_apply ..))
    (fun p x y => Prod.ext (map_mul (A.ρ p) x.1 y.1) (map_mul (B.ρ p) x.2 y.2))

structure Pieces (A : Act Q) (m : ℕ) where
  ι : Type
  [idx : Fintype ι]
  U : ι → Act Q
  killed : ∀ i, (U i).Killed m
  ind : ∀ i, (U i).Indec
  e : A ≃* (∀ i, U i)
  resp : A.Respects (pi U) e
attribute [instance] Pieces.idx

def Pieces.join (e : A ≃* B × C) (he : A.Respects (product B C) e)
    (b : Pieces B m) (c : Pieces C m) : Pieces A m := by
  let U := Sum.elim b.U c.U
  let r : (∀ i, U i) ≃* (∀ i, b.U i) × (∀ i, c.U i) :=
    { toEquiv := Equiv.sumPiEquivProdPi (fun i => (U i).M)
      map_mul' := fun _ _ => rfl }
  refine ⟨_,U,?_,?_,e.trans ((b.e.prodCongr c.e).trans r.symm),?_⟩
  · rintro (i|i)
    · exact b.killed i
    · exact c.killed i
  · rintro (i|i)
    · exact b.ind i
    · exact c.ind i
  intro q x
  have t := he q x
  funext i
  cases i with
  | inl i =>
    change b.e (e (A.ρ q x)).1 i = (b.U i).ρ q (b.e (e x).1 i)
    rw [t]
    exact congrFun (b.resp q (e x).1) i
  | inr i =>
    change c.e (e (A.ρ q x)).2 i = (c.U i).ρ q (c.e (e x).2 i)
    rw [t]
    exact congrFun (c.resp q (e x).2) i

lemma smaller (S : Subgroup A) (hs : ¬∀ x : A, x ∈ S) : Nat.card S < Nat.card A := by
  apply lt_of_le_of_ne (Nat.card_le_card_of_injective (fun x : S => x.val) Subtype.val_injective)
  intro h
  have hs' := ((Nat.bijective_iff_injective_and_card (fun x : S => x.val)).mpr
    ⟨Subtype.val_injective,h⟩).2
  apply hs
  intro x
  obtain ⟨x,rfl⟩ := hs' x
  exact x.2

lemma Killed.sub {S : Subgroup A} {hs} (h : A.Killed m) :
    (A.sub S hs).Killed m := fun x => Subtype.ext (h x.val)

theorem pieces (A : Act Q) (h : A.Killed m) : Nonempty (Pieces A m) := by
  classical
  by_cases hn : Nontrivial A
  · by_cases hi : A.Indec
    · refine ⟨⟨Unit,fun _ => A,fun _ => h,fun _ => hi,
        (MulEquiv.piUnique (fun _ : Unit => A.M)).symm,?_⟩⟩
      intro q x
      rfl
    have hh : ¬∀ f : A →* A, A.Respects A f → (∀ x, f (f x) = f x) →
        (∀ x, f x = 1) ∨ ∀ x, f x = x := fun ht => hi ⟨hn,ht⟩
    obtain ⟨f,hf⟩ := not_forall.mp hh
    obtain ⟨hr,hf⟩ := Classical.not_imp.mp hf
    obtain ⟨hp,hf⟩ := Classical.not_imp.mp hf
    have hR : ∀ q : Q, ∀ x ∈ f.range, A.ρ q x ∈ f.range := by
      rintro q _ ⟨x,rfl⟩
      exact ⟨A.ρ q x,hr q x⟩
    have hK : ∀ q : Q, ∀ x ∈ f.ker, A.ρ q x ∈ f.ker := by
      intro q x hx
      rw [MonoidHom.mem_ker,hr,MonoidHom.mem_ker.mp hx,map_one]
    let B := A.sub f.range hR
    let C := A.sub f.ker hK
    have r : Nat.card B < Nat.card A := by
      apply smaller f.range
      intro hsur
      apply hf
      right
      intro x
      obtain ⟨x,rfl⟩ := hsur x
      exact hp x
    have k : Nat.card C < Nat.card A :=
      smaller f.ker (fun hk => hf (Or.inl fun x => MonoidHom.mem_ker.mp (hk x)))
    obtain ⟨b⟩ := pieces B h.sub
    obtain ⟨c⟩ := pieces C h.sub
    let e : A ≃* B × C := {
      toFun x := (⟨f x,x,rfl⟩,⟨x / f x,by
        rw [MonoidHom.mem_ker,map_div,hp,div_self']⟩)
      invFun y := y.1.val * y.2.val
      map_mul' x y := Prod.ext (Subtype.ext (map_mul f x y)) (Subtype.ext (by
        change (x*y)/f (x*y) = (x/f x)*(y/f y)
        rw [map_mul,div_mul_div_comm]))
      left_inv x := mul_div_cancel _ _
      right_inv y := by
        obtain ⟨⟨_,x,rfl⟩,⟨y,hy⟩⟩ := y
        change f y = 1 at hy
        apply Prod.ext <;> apply Subtype.ext
        · change f (f x * y) = f x
          rw [map_mul,hp,hy,mul_one]
        · change (f x * y) / f (f x * y) = y
          rw [map_mul,hp,hy,mul_one,mul_div_cancel_left] }
    refine ⟨Pieces.join e ?_ b c⟩
    intro q x
    apply Prod.ext
    · exact Subtype.ext (hr q x)
    · apply Subtype.ext
      change A.ρ q x / f (A.ρ q x) = A.ρ q (x/f x)
      rw [hr,map_div]
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    let : Unique A := uniqueOfSubsingleton 1
    refine ⟨⟨Empty,fun _ => A,Empty.elim,Empty.elim,
      MulEquiv.ofUnique,fun _ _ => funext (fun i => Empty.elim i)⟩⟩
termination_by Nat.card A

section
open Finset
variable {ι : Type} (U : ι → Act Q) [Fintype ι]

def proj (i : ι) : (pi U) →* U i where
  toFun x := x i
  map_mul' _ _ := rfl
  map_one' := rfl

def incl [DecidableEq ι] (i : ι) : U i →* (pi U) :=
  MonoidHom.mulSingle (fun i => (U i).M) i

lemma proj_resp (i : ι) : (pi U).Respects (U i) (proj U i) := fun _ _ => rfl

lemma incl_resp [DecidableEq ι] (i : ι) : (U i).Respects (pi U) (incl U i) := by
  intro q x
  funext j
  change Pi.mulSingle (M := fun j => (U j).M) i ((U i).ρ q x) j =
    (U j).ρ q (Pi.mulSingle (M := fun j => (U j).M) i x j)
  by_cases e : j = i
  · subst j; rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne e,map_one]

lemma incl_proj [DecidableEq ι] (x : pi U) :
    ∏ i, incl U i (proj U i x) = x := univ_prod_mulSingle (M := fun i => (U i).M) x

lemma Indec.reverse_card {s : A →* B} {u : B →* A} (h : A.Indec)
    (hb : B.Indec) (hs : A.Respects B s) (hu : B.Respects A u)
    (hi : Function.Injective (u.comp s)) : Nat.card B ≤ Nat.card A := by
  let e := MulEquiv.ofBijective (u.comp s) ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have he : A.Respects A e := hu.comp hs
  let g := s.comp (e.symm.toMonoidHom.comp u)
  have hg : B.Respects B g := hs.comp (he.symm.comp hu)
  by_cases hn : Function.Injective g
  · exact Nat.card_le_card_of_injective u fun _ _ hxy => hn (congrArg (s ∘ e.symm) hxy)
  obtain ⟨x,y,hne⟩ := h.1.exists_pair_ne
  have z (x : A) : s x = 1 :=
    hb.fixed hg hn (congrArg s (e.symm_apply_apply x))
  exact False.elim (hne (hi (congrArg u ((z x).trans (z y).symm))))

lemma Indec.retract (h : A.Indec)
    (t : A →* pi U) (r : pi U →* A) (ht : A.Respects (pi U) t)
    (hr : (pi U).Respects A r) (he : ∀ x, r (t x) = x) :
    ∃ i, Nat.card A ≤ Nat.card (U i) ∧ ((U i).Indec → Nat.card (U i) ≤ Nat.card A) := by
  classical
  let f (i : ι) := r.comp ((incl U i).comp ((proj U i).comp t))
  have hf (i) : A.Respects A (f i) := hr.comp ((incl_resp U i).comp ((proj_resp U i).comp ht))
  have e : (∏ i, f i) = MonoidHom.id A := by
    ext x
    simp only [MonoidHom.finsetProd_apply, f,MonoidHom.comp_apply,← map_prod,incl_proj,he,
      MonoidHom.id_apply]
  obtain ⟨i,_,hi⟩ := h.factor f hf univ (by rw [e]; exact Function.injective_id)
  exact ⟨i,Nat.card_le_card_of_injective ((proj U i).comp t) fun _ _ he =>
    hi (congrArg (fun x => r (incl U i x)) he), fun hb =>
    h.reverse_card (s := (proj U i).comp t) (u := r.comp (incl U i)) hb
      ((proj_resp U i).comp ht) (hr.comp (incl_resp U i)) hi⟩

end
end TwoProfiles.Tests.Act
