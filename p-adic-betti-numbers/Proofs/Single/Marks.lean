module

public import Proofs.Single.Quotient

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
variable {D P Q B A Y : Type} [Group D] [Group P] [Group Q] [Group B]
variable {p : ℕ} (e : FreeGroup Bool →* P) (π : P →* Q) (q : D × P →* H) (b : D →* B)
    (v : H →* B × Q)

variable [Fintype J] (w : Expr Y A) (σ : A → D × Q)
    (θ : GroupOf J w.word →* D × P) (hf : fitting p e π σ w θ)
    (hv : projects π q b v)

def update (b : D →* B) (σ : A → D × Q) : A → B × Q := b.prodMap (MonoidHom.id Q) ∘ σ

include hf hv in
theorem marks :
    (∀ a, (v ∘ signs w.word (q.comp θ)) (.inl a) =
      frame (fun i => (1,π (e (of i)))) (pad (update b σ)) a) ∧
    (∀ a, (v ∘ signs w.word (q.comp θ)) (.inr a) =
      frame (fun i => (1,π (e (of i)))) (pad (update b σ)) a) := by
  have ha (x : Letters J (Y ⊕ A)) : (v ∘ signs w.word (q.comp θ)) x =
      (b.prodMap (MonoidHom.id Q)) (reduce π (signs w.word θ x)) :=
    hv.1 (signs w.word θ x)
  have he (a : Frame J (Y ⊕ A)) :
      (b.prodMap (MonoidHom.id Q)) (frame (fun i => (1,π (e (of i)))) (pad σ) a) =
      frame (fun i => (1,π (e (of i)))) (pad (update b σ)) a := by
    rcases a with x|i|j|y|a <;> simp [frame,pad,update] <;> exact map_one (b.prodMap (MonoidHom.id Q))
  constructor
  · intro a; rw [ha,hf.2.1,he]
  intro a; rw [ha,hf.2.2.1,he]

include hf hv in
lemma shadows [Finite H] (hg : IsPGroup p H)
    (hd : deep π q) (he : ∀ x : P, ∃ a, q (1,e a) = q (1,x))
    (N : Subgroup H) (hn : ∀ j, signs w.word (q.comp θ) (.inl (handle j true)) ∈ N) :
    v.ker ≤ N := by
  rw [hv.2]
  apply reach e π q hg hd he hf.2.2.2 N
  intro j
  let a := signs w.word θ (.inl (handle j true))
  have ha : a.1 = 1 := congrArg Prod.fst (hf.2.1 (handle j true))
  change q (1,a.2) ∈ N
  rw [← ha]
  exact hn j

include hf hv in
lemma fills [Finite H] (hg : IsPGroup p H)
    (hd : deep π q) (he : ∀ x : P, ∃ a, q (1,e a) = q (1,x))
    (ht : Function.Surjective (FreeGroup.lift (update b σ))) :
    Function.Surjective (q.comp θ) := by
  let L := q.comp θ
  have hk : v.ker ≤ L.range := shadows e π q b v w σ θ hf hv hg hd he L.range
    (fun j => ⟨PresentedGroup.of (.inl (handle j true)),rfl⟩)
  let t : FreeGroup A →* GroupOf J w.word :=
    FreeGroup.lift fun a => PresentedGroup.of (.inl (port (.inr a)))
  have ht' : (v.comp L).comp t = FreeGroup.lift (update b σ) := by
    ext a : 1
    unfold t; rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    exact (marks e π q b v w σ θ hf hv).1 (port (.inr a))
  intro x
  obtain ⟨a,ha⟩ := ht (v x)
  rw [← ht'] at ha
  have hh : x * (L (t a))⁻¹ ∈ v.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show v (L (t a)) = v x from ha,mul_inv_cancel]
  exact (L.range.mul_mem_cancel_right (L.range.inv_mem (show L (t a) ∈ L.range from ⟨_,rfl⟩))).mp (hk hh)

end PadicBetti.Single
