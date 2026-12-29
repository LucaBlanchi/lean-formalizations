module

public import Proofs.Instructions
public import Proofs.Count

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {T V W K : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem rank_eq (E : V ≃ₗ[K] W) (S : Submodule K V) (D : Submodule K W)
    (h : ∀ x, x ∈ S ↔ E x ∈ D) : Module.finrank K S = Module.finrank K D := by
  apply LinearEquiv.finrank_eq (E.ofSubmodules S D ?_)
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  simpa using h (E.symm x)

namespace Letters

variable (L : Letters T) (l : Side → List Step)

abbrev Inputs (l : Side → List Step) := Unit ⊕ Unit ⊕ Ports l

def input (l : Side → List Step) : Expr (Inputs l) T := .atom (.inl ())
def aux (l : Side → List Step) : Expr (Inputs l) T := .atom (.inr (.inl ()))

def circuit (s : Side) := execute L (l s) (input l)
  (fun i => Expr.atom (X := Inputs l) (.inr (.inr ⟨s,i⟩)))

def rows : Set (Expr (Inputs l) T) :=
  insert (diff L.horiz (input l))
    (insert ((diff L.cutoff (aux l)).sub (input l))
      (⋃ t : Test, insert ((circuit L l (t,false)).2.sub (circuit L l (t,true)).2)
        ((circuit L l (t,false)).1 ∪ (circuit L l (t,true)).1)))

theorem finite_rows : (rows L l).Finite := by
  apply Set.Finite.insert
  apply Set.Finite.insert
  apply Set.finite_iUnion
  intro t
  exact ((execute_finite L _ _ _).union (execute_finite L _ _ _)).insert _

def pack (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d : ℕ → ℕ) :
    (Inputs l → V) ≃ₗ[K] V × V × (Ports (fun i => (l i).map (relabel d)) → V) where
  toFun f := (f (.inl ()),f (.inr (.inl ())),fun i =>
    f (.inr (.inr ⟨i.1,Fin.cast (List.length_map (relabel d)) i.2⟩)))
  invFun x := Sum.elim (fun _ => x.1) (Sum.elim (fun _ => x.2.1)
    (fun i => x.2.2 ⟨i.1,Fin.cast (List.length_map (relabel d)).symm i.2⟩))
  left_inv f := by funext i; rcases i with _|(_|⟨j,k⟩) <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {L} {B : T → Module.End K V} {a h : Module.End K V} {p : ℕ}
  {d : ℕ → ℕ} (hm : Marks B a h p L d)

theorem pack_apply (d : ℕ → ℕ) (f : Inputs l → V) :
    pack l K V d f = (f (.inl ()),f (.inr (.inl ())),fun i =>
      f (.inr (.inr ⟨i.1,Fin.cast (List.length_map (relabel d)) i.2⟩))) := rfl

include hm in
theorem rows_spec (f : Inputs l → V) :
    f ∈ Expr.sol (rows L l) B ↔
      let x := pack l K V d f
      (h-1) x.1 = 0 ∧ (a^(p^4)-1) x.2.1 = x.1 ∧
        runs a h (fun i => (l i).map (relabel d)) x.1 x.2.2 := by
  have he (t : Test) (b : Bool) (y : V) :
      Step.run a h ((l (t,b)).map (relabel d)) (f (.inl ()))
        (fun i => f (.inr (.inr ⟨(t,b), Fin.cast (List.length_map (relabel d)) i⟩))) y ↔
      (∀ e ∈ (circuit L l (t,b)).1, Expr.eval B f e = 0) ∧
        y = Expr.eval B f (circuit L l (t,b)).2 :=
    execute_spec hm f (l (t,b)) (input l)
      (fun i => Expr.atom (X := Inputs l) (.inr (.inr ⟨(t,b),i⟩))) y
  change (∀ e ∈ rows L l, Expr.eval B f e = 0) ↔ _
  simp only [rows,Set.forall_mem_insert,Set.forall_mem_iUnion,Set.forall_mem_union,Expr.eval,
    diff,input,aux,hm.horiz,hm.cutoff,sub_eq_zero,LinearMap.sub_apply,Module.End.one_apply,
    pack_apply,runs,he]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => ?_))
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨_,⟨h₂,rfl⟩,h₃,h₁⟩
  · rintro ⟨_,⟨hl,rfl⟩,hr,e⟩
    exact ⟨e,hl,hr⟩

include hm in
theorem rows_rank :
    Module.finrank K (Expr.sol (rows L l) B) =
      let m := fun i => (l i).map (relabel d)
      Module.finrank K (Submodule.span K {x : V × V × (Ports m → V) |
        (h-1) x.1 = 0 ∧ (a^(p^4)-1) x.2.1 = x.1 ∧ runs a h m x.1 x.2.2}) := by
  let E := pack l K V d
  let R := Expr.sol (rows L l) B
  have H := (E.submoduleMap R).finrank_eq
  refine H.trans ?_
  rw [Submodule.map_equiv_eq_comap_symm,← Submodule.span_eq (Submodule.comap _ _)]
  apply congrArg (fun s : Set _ => Module.finrank K (Submodule.span K s))
  ext x
  simpa [R,E] using rows_spec l hm (E.symm x)

end Letters

end PadicBetti.Covers
