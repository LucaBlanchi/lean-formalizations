module

public import Proofs.Fibres

@[expose] public noncomputable section

namespace SoficEntropy.System

open Classical Finset

variable {X Y B W E : Type} [Fintype W]

abbrev Rows (X E : Type) (I : Finset Y) (J : Finset W) := E ⊕ X ⊕ ↥I ⊕ ↥J

variable (S : System X Y B W) (H₂ : Bits Y →ₗ[F] Bits E)
  (I : Finset Y) (J : Finset W)

/-- All checks, including the recorded bits, on unrestricted candidate
vectors. A row is indexed by a check, an x-coordinate, or a recorded bit. -/
def rows (b : Bits B) : Bits Y × Bits W →ₗ[F] Bits (Rows X E I J) :=
  LinearMap.pi fun r =>
    match r with
    | .inl e => (LinearMap.proj e).comp (H₂.comp (LinearMap.fst F _ _))
    | .inr (.inl x) => (LinearMap.applyₗ (shape x)).comp
        ((S.T b).comp (LinearMap.fst F _ _) - (S.H.dualMap.comp pairing).comp (LinearMap.snd F _ _))
    | .inr (.inr (.inl i)) => (LinearMap.proj i.val).comp (LinearMap.fst F _ _)
    | .inr (.inr (.inr j)) => (LinearMap.proj j.val).comp (LinearMap.snd F _ _)

def rhs (X E : Type) {I : Finset Y} {J : Finset W} (a : Bits I × Bits J) :
    Bits (Rows X E I J) :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim a.1 a.2))

variable [Fintype X]

lemma rows_iff (b : Bits B) (a : Bits I × Bits J) (v : Bits Y × Bits W) :
    S.rows H₂ I J b v = rhs X E a ↔
      H₂ v.1 = 0 ∧ S.T b v.1 = S.H.dualMap (pairing v.2) ∧
        (recordAt I v.1,recordAt J v.2) = a := by
  constructor
  · intro h
    refine ⟨funext (fun e => congrFun h (.inl e)),?_,Prod.ext
      (funext fun i => congrFun h (.inr (.inr (.inl i))))
      (funext fun j => congrFun h (.inr (.inr (.inr j))))⟩
    apply LinearMap.ext
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ,LinearMap.pi_apply_eq_sum_univ (S.H.dualMap _)]
    apply sum_congr rfl
    intro i _
    exact congrArg (x i • ·) (sub_eq_zero.mp (congrFun h (.inr (.inl i))))
  · rintro ⟨h,e,k⟩
    funext r
    rcases r with i | i | i | i
    · exact congrFun h i
    · change S.T b v.1 (shape i) - S.H.dualMap (pairing v.2) (shape i) = 0
      rw [e,sub_self]
    · exact congrFun (congrArg Prod.fst k) i
    · exact congrFun (congrArg Prod.snd k) i

lemma count_rows (h : LinearMap.ker H₂ = S.Z) (b : Bits B) (a : Bits I × Bits J) :
    Nat.card {v // S.rows H₂ I J b v = rhs X E a} = S.completions I J b a := by
  let f : {x : S.solutions b // S.recording I J b x = a} →
      {v // S.rows H₂ I J b v = rhs X E a} := fun x =>
    ⟨(x.val.val.1.val,x.val.val.2),(S.rows_iff _ _ _ _ _ _).mpr
      ⟨LinearMap.mem_ker.mp (h.symm ▸ x.val.val.1.property),
        (S.mem_solutions _ _).mp x.val.property,x.property⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext
      (congrArg (fun t => t.val.1) he)) (congrArg (fun t => t.val.2) he)))
  · rintro ⟨v,hv⟩
    obtain ⟨hy,he,ha⟩ := (S.rows_iff _ _ _ _ _ _).mp hv
    have hz : v.1 ∈ S.Z := h ▸ LinearMap.mem_ker.mpr hy
    exact ⟨⟨⟨(⟨v.1,hz⟩,v.2),(S.mem_solutions b _).mpr he⟩,ha⟩,rfl⟩

end SoficEntropy.System
