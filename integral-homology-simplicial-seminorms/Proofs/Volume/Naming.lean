module
public import Proofs.Volume.Budget
public import Proofs.Volume.RecursiveGroup
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Words Digits Primrec
open scoped Classical
variable {G : Type} [Group G]

lemma efficient [Group.IsFinitelyPresented G] (v : F →* G) :
    ∃ (A : Names G) (f : W → ℕ), Primrec f ∧ ∀ w, A.read (f w) = v (FreeGroup.mk w) := by
  obtain ⟨n,S,h,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G:=G)
  let R := FreeGroup.toWord '' S
  have hR : FreeGroup.mk '' R = S := by
    simp only [R,Set.image_image,FreeGroup.mk_toWord,Set.image_id']
  have er : Nonempty (G ≃* PresentedGroup (FreeGroup.mk '' R)) := by rw [hR]; exact ⟨e⟩
  obtain ⟨r⟩ := er
  obtain ⟨A,hA⟩ := effective r (basic (finite_test (h.image FreeGroup.toWord)))
  let ρ := PresentedGroup.mk (FreeGroup.mk '' R)
  have gen (x : Bool × Bool) : ∃ w, ρ (FreeGroup.mk w) = r (v (FreeGroup.mk [x])) := by
    obtain ⟨l,hl⟩ := PresentedGroup.mk_surjective _ (r (v (FreeGroup.mk [x])))
    exact ⟨l.toWord,by rw [FreeGroup.mk_toWord];exact hl⟩
  choose w hw using gen
  have p : Primrec (fun l : W => l.flatMap w) :=
    list_flatMap Primrec.id (Primrec₂.mk ((dom_finite w).comp snd))
  have ee (l : W) : ρ (FreeGroup.mk (l.flatMap w)) = r (v (FreeGroup.mk l)) := by
    induction l with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x l ih =>
      rw [List.flatMap_cons,← FreeGroup.mul_mk,map_mul,hw,ih,← map_mul,← map_mul,FreeGroup.mul_mk]
      rfl
  refine ⟨A,_,Primrec.encode.comp p,fun l => ?_⟩
  rw [hA,decoding,rawName,Encodable.encodek]
  exact (r.symm_apply_eq).mpr (ee l)

def triangle (f : W → ℕ) (x y : W) := [f [],f x,f (x++y)]
def pairExpr (f : W → ℕ) (i : ℕ) : Expr :=
  ([triangle f (slot 0 i) (slot 1 i)],[triangle f (slot 1 i) (slot 0 i)])

lemma pair_pr {f : W → ℕ} (p : Primrec f) : Primrec (pairExpr f) := by
  have h (j k : ℕ) : Primrec (fun i => [triangle f (slot j i) (slot k i)]) :=
    list_cons.comp (list_cons.comp (const _)
      (list_cons.comp (p.comp (slot_pr j))
        (list_cons.comp (p.comp (list_append.comp (slot_pr j) (slot_pr k))) (const [])))) (const [])
  exact (h 0 1).pair (h 1 0)

lemma pair_value {A : Names G} {v : F →* G} {f : W → ℕ}
    (h : ∀ w, A.read (f w) = v (FreeGroup.mk w)) (i : ℕ) :
    value A 2 (pairExpr f i) =
      cell (v (FreeGroup.mk (slot 0 i))) (v (FreeGroup.mk (slot 1 i))) -
      cell (v (FreeGroup.mk (slot 1 i))) (v (FreeGroup.mk (slot 0 i))) := by
  have e (x y : W) : expand A 2 [triangle f x y] = cell (v (FreeGroup.mk x)) (v (FreeGroup.mk y)) := by
    have q : tuple A 2 (triangle f x y) = ![1,v (FreeGroup.mk x),v (FreeGroup.mk x)*v (FreeGroup.mk y)] := by
      funext j
      fin_cases j <;> simp [tuple,triangle,h,← FreeGroup.one_eq_mk,← FreeGroup.mul_mk,List.getD]
    rw [expand_cons,q,cell]
    simp [expand,tally]
  exact congrArg₂ (· - ·) (e _ _) (e _ _)

end ZeroSeminorm.Vol
