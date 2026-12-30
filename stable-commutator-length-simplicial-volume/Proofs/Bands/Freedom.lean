module
public import Proofs.Bands.Closure

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {E D J B : Type} [Group E] [Group D] [Group J] [Group B] {ι : Type}
variable (p : FreeGroup ι →* B) (hp : Surjective p) (j : B →* J)

lemma subtract {d : ℝ} {q : Dual E} (hq : QM d q) (a : E →* Multiplicative ℝ) :
    QM d (q - evaluate a) := by
  have ha := eval_zero a
  constructor
  · intro x n
    simp only [LinearMap.sub_apply,hq.power,ha.power,mul_sub]
  · intro x y
    simp only [LinearMap.sub_apply,hq.conj,ha.conj]
  · intro x y
    have e := abs_nonpos_iff.mp (ha.defect x y)
    simp only [LinearMap.sub_apply,abs_le]
    constructor <;> linarith [(abs_le.mp (hq.defect x y)).1,(abs_le.mp (hq.defect x y)).2]

lemma adjust (q : Dual (Presented p hp j)) :
    ∃ a : Presented p hp j →* Multiplicative ℝ, a.comp (base p hp j) = 1 ∧
      ∀ i, evaluate a (atom (xs p hp j (FreeGroup.of i))) = q (atom (xs p hp j (FreeGroup.of i))) := by
  let x := FreeGroup.lift (fun i => Multiplicative.ofAdd (q (atom (xs p hp j (FreeGroup.of i)))))
  obtain ⟨a,⟨h,e,_⟩,_⟩ := presentation p hp j (FreeGroup.closure_range_of ι)
    (1 : J →* Multiplicative ℝ) x x⁻¹ (fun _ _ _ _ => Commute.all _ _) (by simp)
  refine ⟨a,h,?_⟩
  intro i
  rw [eval_atom,← MonoidHom.comp_apply,e]
  simp [x]

def seeds (s : Set J) := base p hp j '' s ∪ (xs p hp j '' Set.range FreeGroup.of)

lemma enough {s : Set J} (hs : Subgroup.closure s = ⊤)
    (K : Type) [CommGroup K] (h : Presented p hp j →* K)
    (hh : ∀ x ∈ seeds p hp j s, h x = 1) : h = 1 := by
  have hb : h.comp (base p hp j) = 1 :=
    MonoidHom.eq_of_eqOn_dense hs (fun x hx => hh _ (Or.inl ⟨x,hx,rfl⟩))
  have hx : h.comp (xs p hp j) = 1 :=
    MonoidHom.eq_of_eqOn_dense (FreeGroup.closure_range_of ι)
      (fun x hx => hh _ (Or.inr ⟨x,hx,rfl⟩))
  apply presentation_unique p hp j h 1 hb hx
  apply MonoidHom.ext
  intro x
  have e := congrArg h (xs_edge p hp j x)
  rw [map_mul,← MonoidHom.comp_apply h (xs p hp j),hx,← MonoidHom.comp_apply h (base p hp j),hb,
    MonoidHom.one_apply,MonoidHom.one_apply,one_mul] at e
  exact e

end DiagonalAmalgam.Bands
