module

public import Proofs.StarAssign

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers
variable {X T Q K : Type} [Group Q] [Field K]
variable (S : Set (Expr X T)) (ρ : T → Q)

def rows (K : Type) [Field K] :
    (X → Q → K) →ₗ[K] (Row S → Q → K) where
  toFun g i := Expr.trans K ρ i.2 (Expr.eval (Expr.trans K ρ) g i.1.val) -
    Expr.eval (Expr.trans K ρ) g i.1.val
  map_add' f g := by
    funext i
    simp only [Expr.eval_add,map_add,Pi.add_apply]; abel
  map_smul' c f := by
    funext i
    simp only [Expr.eval_smul,map_smul,Pi.smul_apply,smul_sub,RingHom.id_apply]

lemma comm_map {G B : Type} [Group G] [Group B] (f : B →* G) (a b : B) :
    f (comm a b) = comm (f a) (f b) := by simp [comm]

lemma computation (f : Alphabet S → Q → K) (i : Row S) :
    jac K (tag S ρ) (rel (word S)) f i = rows S ρ K (take S f) i := by
  let G := evaluate (tag S ρ) f
  let H := G.comp (hIn.comp (branch (word S) i))
  let L := G.comp (lIn i)
  have he (j : Fin 4) : H (FreeGroup.of j) = G (heads S i j) := by
    simp [H,heads,branch]
  have hl (j : Fin 4) : (L (FreeGroup.of j)).base = 1 := by
    rw [show L (FreeGroup.of j) = G (FreeGroup.of (.inr (i,j))) from rfl,show G =
      evaluate (tag S ρ) f from rfl,evaluate_of]; rfl
  have hh : L V = 1 := by
    rw [V,map_mul,comm_map,comm_map,comm_kill _ _ (hl _) (hl _),
      comm_kill _ _ (hl _) (hl _),one_mul]
  have h₀ : (H (FreeGroup.of 0)).base = 1 := by
    rw [he]; change (evaluate (tag S ρ) f (FreeGroup.of (.inl (left i)))).base = 1
    rw [evaluate_of]; rfl
  have h₁ : (H (FreeGroup.of 1)).base = 1 := by
    rw [he]; change (evaluate (tag S ρ) f (FreeGroup.of (.inl (right i)))).base = 1
    rw [evaluate_of]; rfl
  have h₂ : (H (FreeGroup.of 2)).base = ρ i.2 := by
    rw [he]; change (evaluate (tag S ρ) f (FreeGroup.of (.inl (.inr (pr i 0))))).base = _
    rw [evaluate_of]; rfl
  have h₃' : H (FreeGroup.of 3) = Lift.up (Expr.eval (Expr.trans K ρ) (take S f) i.1.val) :=
    (he 3).trans (fourth_eval _ _ _ _)
  change (G (rel (word S) i)).fibre = _
  rw [rel,map_mul,map_inv]
  change (H V * (L V)⁻¹).fibre = _
  rw [hh,inv_one,mul_one,V,map_mul,comm_map,comm_map,comm_kill _ _ h₀ h₁,one_mul,h₃',
    comm,Lift.up_shift,h₂,Lift.up_sub]
  rfl

lemma rows_range :
    LinearMap.range (jac K (tag S ρ) (rel (word S))) = LinearMap.range (rows S ρ K) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,(funext (computation S ρ g)).symm⟩
  rintro ⟨g,rfl⟩
  let t : Alphabet S → Q → K := Sum.elim (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim g (fun _ => 0)))) (fun _ => 0)
  exact ⟨t,funext (computation S ρ t)⟩

lemma scalar_sum [Fintype Q] (f : X → Q → K) (e : Expr X T) :
    ∑ q, Expr.eval (Expr.trans K ρ) f e q =
      Expr.eval (fun _ => (1:Module.End K K)) (fun x => ∑ q, f x q) e := by
  induction e with
  | atom => rfl
  | zero => simp [Expr.eval]
  | sub a b ha hb => simp [Expr.eval,Finset.sum_sub_distrib,ha,hb]
  | shift t a ha =>
    rw [Expr.eval,Expr.eval,Module.End.one_apply,← ha]
    exact Equiv.sum_comp (Equiv.mulRight (ρ t)) _

lemma unshift (f : Q → K) (h : ∀ t, Expr.trans K ρ t f = f)
    (hs : Function.Surjective (FreeGroup.lift ρ)) (q : Q) : f q = f 1 := by
  obtain ⟨x,rfl⟩ := hs q
  suffices hh : ∀ y, f (y*FreeGroup.lift ρ x) = f y by simpa using hh 1
  induction x using FreeGroup.induction_on with
  | one => simp
  | of t => intro y; rw [FreeGroup.lift_apply_of]; exact congrFun (h t) y
  | inv_of t ht => intro y; rw [map_inv]; simpa using (ht (y*(FreeGroup.lift ρ (FreeGroup.of t))⁻¹)).symm
  | mul a b ha hb => intro y; rw [map_mul,← mul_assoc,hb,ha]

lemma rows_ker [Fintype Q] [NeZero (Fintype.card Q : K)]
    (h : ∀ f : X → K, f ∈ Expr.sol S (fun _ => (1:Module.End K K)))
    (hs : Function.Surjective (FreeGroup.lift ρ)) :
    LinearMap.ker (rows S ρ K) = Expr.sol S (Expr.trans K ρ) := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro hf e he
    let x := Expr.eval (Expr.trans K ρ) f e
    have hh : ∀ t, Expr.trans K ρ t x = x := fun t =>
      sub_eq_zero.mp (congrFun hf (⟨e,he⟩,t))
    have hz : ∑ q, x q = 0 := (scalar_sum ρ f e).trans (h _ e he)
    simp only [unshift ρ x hh hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
    funext q; exact (unshift ρ x hh hs q).trans ((mul_eq_zero.mp hz).resolve_left (NeZero.ne _))
  intro hf
  funext i
  simp [rows,hf _ i.1.property]

end PadicBetti.Power
