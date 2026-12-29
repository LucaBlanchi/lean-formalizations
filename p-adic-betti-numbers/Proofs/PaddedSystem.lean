module

public import Proofs.Sixth
public import Proofs.DirectSum

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical

variable {X T Q K : Type} [Group Q] [Field K]

namespace Padding

variable {A : Type}

theorem split (x y : List (A × Bool)) :
    FreeGroup.mk (x ++ y) = FreeGroup.mk x * FreeGroup.mk y := rfl

theorem strips {G : Type} [Group G] (F : FreeGroup A →* G)
    {n : ℕ} (a : Fin n → A) (z : G)
    (comm : ∀ i j, Commute (F (FreeGroup.of (a i))) (F (FreeGroup.of (a j))))
    (mid : ∀ i, Commute (F (FreeGroup.of (a i))) z) :
    F (FreeGroup.mk (List.ofFn fun i => (a i,true))) * z *
      F (FreeGroup.mk (List.ofFn fun i => (a i,false))) = z := by
  induction n generalizing z with
  | zero =>
    simp only [List.ofFn_zero]
    change F 1 * z * F 1 = z
    simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    change F (FreeGroup.of (a 0) * FreeGroup.mk (List.ofFn (fun i : Fin n => (a i.succ,true)))) *
      z * F ((FreeGroup.of (a 0))⁻¹ * FreeGroup.mk (List.ofFn (fun i : Fin n =>
        (a i.succ,false)))) = _
    rw [map_mul,map_mul,map_inv,mul_assoc,← mul_assoc z]
    have HH := ih (fun i => a i.succ) (z * (F (FreeGroup.of (a 0)))⁻¹)
      (fun i j => comm i.succ j.succ)
      (fun i => (mid i.succ).mul_right (comm i.succ 0).inv_right)
    rw [mul_assoc,← mul_assoc _ (_ * _⁻¹),HH,← mul_assoc,(mid 0).eq,mul_inv_cancel_right]

end Padding

namespace Construction

variable (S : Set (Expr X T)) (n : ℕ)

abbrev Translators := T ⊕ (S × Fin n)
abbrev Generators := X ⊕ Translators S n

def embed : X ⊕ T → Generators S n := Sum.map id Sum.inl
def marker (e : S) (r : Fin n) : Generators S n := .inr (.inr (e,r))

def core (e : S) : List (Generators S n × Bool) :=
  e.val.word.toWord.map (Prod.map (embed S n) id)

def relator : S → List (Generators S n × Bool) :=
  Padding.pad (marker S n) (core S n)

def rels : Set (FreeGroup (Generators S n)) := Set.range fun e => FreeGroup.mk (relator S n e)

def words : Set (Expr X (Translators S n)) := Expr.rename id Sum.inl '' S

def extend (ρ : T → Q) : Translators S n → Q := Sum.elim ρ (fun _ => 1)

theorem disjoint (e : S) (x : Generators S n × Bool) (hx : x ∈ core S n e) (j : S)
    (r : Fin n) : x.1 ≠ marker S n j r := by
  obtain ⟨⟨y,b⟩,_,rfl⟩ := List.mem_map.mp hx
  cases y <;> simp [embed,marker]

theorem reduced (e : S) : FreeGroup.IsReduced (core S n e) := by
  rw [FreeGroup.IsReduced,core,List.isChain_map]
  apply List.IsChain.imp _ FreeGroup.isReduced_toWord
  rintro ⟨x,b⟩ ⟨y,c⟩ h e
  apply h
  change embed S n x = embed S n y at e
  cases x <;> cases y <;> simp_all [embed]

theorem small [Fintype S] : ∃ n, Sixth (relator S n) := by
  let L := Finset.univ.sup (fun e : S => e.val.word.toWord.length)
  let n := 4*L+10
  refine ⟨n,Padding.cancellation (marker S n) (core S n) (by omega)
    (by intro i j r s h; simpa [marker] using h) (disjoint S n) (reduced S n) ?_⟩
  intro i
  have H : i.val.word.toWord.length ≤ L := Finset.le_sup
    (f := fun e : S => e.val.word.toWord.length) (Finset.mem_univ i)
  simp only [core,List.length_map]
  omega

theorem core_word (e : S) : FreeGroup.mk (core S n e) = FreeGroup.map (embed S n) e.val.word := by
  change FreeGroup.map (embed S n) (FreeGroup.mk _) = _
  rw [FreeGroup.mk_toWord]

theorem core_image {G : Type} [Group G] (F : FreeGroup (Generators S n) →* G) (e : S) :
    F (FreeGroup.mk (core S n e)) = (F.comp (FreeGroup.map (embed S n))) (e.val.word) := by
  rw [core_word]; rfl

theorem killed (ρ : T → Q) (w : FreeGroup (Generators S n)) (hw : w ∈ rels S n) :
    FreeGroup.lift (Sum.elim (fun _ : X => (1:Q)) (extend S n ρ)) w = 1 := by
  let F := FreeGroup.lift (Sum.elim (fun _ : X => (1:Q)) (extend S n ρ))
  obtain ⟨e,rfl⟩ := hw
  have hm (i : Fin n) : F (FreeGroup.of (marker S n e i)) = 1 := by
    simp [F,marker,extend]
  change F (FreeGroup.mk (Padding.pad _ _ _)) = _
  rw [Padding.pad,Padding.split,Padding.split,map_mul,map_mul,
      Padding.strip,Padding.strip,Padding.strips F (marker S n e) _
        (by intros; simp [hm]) (by intros; simp [hm]),core_image]
  rw [FreeGroup.lift_unique _ (f := Sum.elim (fun _ : X => (1:Q)) ρ) (by
      rintro (_|_) <;> simp [F,embed,extend]),Expr.killed]

theorem realize (K : Type) [Field K] (ρ : T → Q) :
    Realizes (words S n) K (extend S n ρ) (rels S n) := by
  intro f F hx ht
  have H (e : S) : F (FreeGroup.mk (relator S n e)) =
      Lift.up (Expr.eval (Expr.trans K ρ) f e.val) := by
    have hc : F (FreeGroup.mk (core S n e)) = Lift.up (Expr.eval (Expr.trans K ρ) f e.val) := by
      rw [core_image]
      apply Expr.linearize <;> intro i <;> simp only [MonoidHom.comp_apply]
      · exact hx i
      · exact ht (.inl i)
    have hm (i : Fin n) : (F (FreeGroup.of (marker S n e i))).base = 1 :=
      ht (.inr (e,i))
    rw [relator,Padding.pad,Padding.split,Padding.split,map_mul,map_mul,hc]
    exact Padding.strips F (marker S n e) _
      (fun i j => Lift.up_commute _ _ (hm i) (hm j)) (fun i => Lift.up_commute _ _ (hm i) rfl)
  change _ ↔ ∀ e ∈ words S n, Expr.eval _ _ e = 0
  simp only [rels,Set.forall_mem_range,H,Lift.up_iff,words,Set.forall_mem_image,Expr.eval_rename]
  exact Subtype.forall

end Construction

end PadicBetti.Covers
