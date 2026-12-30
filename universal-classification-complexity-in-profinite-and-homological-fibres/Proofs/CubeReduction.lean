module

public import Proofs.CubePair
public import Proofs.LocalizedFinite

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
open ProfiniteFibres.Dilation ProfiniteFibres.Affine
variable {A : Type} [CommGroup A] {j : RankFour →* A} {m : ℕ}

abbrev ModVec (A : Type) [CommGroup A] (m : ℕ) := Four → A →* Multiplicative (ZMod m)

def Standard (v : ModVec A m) (j : RankFour →* A) :=
  ∀ i x, (v i (j x)).toAdd = (vector x i : ZMod m)

lemma reduction [NeZero m] (h : Localized j) (hm : m.Coprime q) :
    ∃ v : ModVec A m, Standard v j := by
  let F := Multiplicative (ZMod m)
  have hc : (Nat.card F).Coprime q := by
    rw [Nat.card_congr (Multiplicative.toAdd : F ≃ ZMod m),Nat.card_zmod]; exact hm
  let t : MulAut F := MulEquiv.ofBijective (powMonoidHom q) hc.pow_left_bijective
  choose v hv using fun i => lift h (reduce_coord i m) t (fun x => (map_pow _ _ _).symm)
  exact ⟨v,fun i x => congrArg Multiplicative.toAdd (Extends.on_base _ _ (hv i) x)⟩

def planeForm (v : ModVec A m) (i : Fin 2 → Four) : Alt A (ZMod m) where
  B x y := (v (i 0) x).toAdd * (v (i 1) y).toAdd - (v (i 1) x).toAdd * (v (i 0) y).toAdd
  mul := by intro a b c; simp; ring
  swap := by intro a b; ring

variable {v : ModVec A m}

lemma frame (hv : Standard v j) :
    ∃ a b c e : A, (∀ x, (planeForm v Sum.inl).B e x = 0) ∧
      (∀ x, (planeForm v Sum.inl).B c x = 0) ∧
      (planeForm v Sum.inl).B a b = 1 ∧ (planeForm v Sum.inr).B c e = 1 := by
  unfold Standard at hv
  let x : Plane := .ofAdd ![1,0]
  let y : Plane := .ofAdd ![0,1]
  refine ⟨j (x,1),j (y,1),j (1,x),j (1,y),?_,?_,?_,?_⟩ <;>
    simp [planeForm,hv,vector,x,y]

lemma first_val (hv : Standard v j) (x y : RankFour) :
    (planeForm v Sum.inl).B (j x) (j y) = (area x.1 y.1 : ZMod m) := by
  unfold Standard at hv
  simp [planeForm,hv,vector,area]

lemma second_val (hv : Standard v j) (x y : RankFour) :
    (planeForm v Sum.inr).B (j x) (j y) = (area x.2 y.2 : ZMod m) := by
  unfold Standard at hv
  simp [planeForm,hv,vector,area]

end Chains
end ProfiniteFibres.Ordinary
