module

public import Proofs.Nonscalar
public import Proofs.CrossFactors

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

def Indecomposable (G : Type) [Group G] :=
  ∀ (U : Subgroup G) [U.FiniteIndex] (H L : Type) [Group H] [Group L],
    (H × L ≃* U) → Subsingleton H ∨ Subsingleton L

open FreeBase SemidirectProduct

variable {A P B : Type} [CommGroup A] [IsMulTorsionFree A] [Group P] [Group B]
  {α : P →* MulAut A} {d : Torus →* MulAut A} {t : P →* Torus} {p : P →* B}
  (hd : Scales d)
  (hp : Function.Surjective p) (hi : Independent B) (hJ : Independent t.ker)
  (hu : ∀ w, p w = 1 → α w = d (t w))
  {U : Subgroup (Ext α)} [U.FiniteIndex] [Infinite B]

include hp hi in
omit [IsMulTorsionFree A] [Infinite B] in
lemma cross_base {x y : Ext α} (hc : Across U x y) :
    p x.right = 1 ∨ p y.right = 1 := by
  let f := p.comp (rightHom (φ:=α))
  have hs : Function.Surjective f := hp.comp rightHom_surjective
  have := Subgroup.FiniteIndex.map_of_surjective U hs
  exact (hc.image f).elim hi

include hd hp hi hJ hu in
lemma cross_zero {x y : Ext α} (hc : Across U x y)
    (hy : p y.right ≠ 1) (ha : α y.right ≠ 1) : x.right = 1 := by
  have hx := (cross_base hp hi hc).resolve_right hy
  have hz : t x.right = 1 := by
    by_contra hn
    apply ha
    apply cross_lattice hc
    intro a e
    by_contra h
    rw [hu _ hx] at e
    exact hn (scalar_fixed hd h e)
  have := Subgroup.FiniteIndex.map_of_surjective U (rightHom_surjective (φ:=α))
  exact torus_kernel hi hJ hp (hc.image rightHom) hz hy

variable {H L : Type} [Group H] [Group L]

omit [IsMulTorsionFree A] [U.FiniteIndex] in
lemma across_parts (e : H × L ≃* U) (x : H) (y : L) :
    Across U (e (x,1)).val (e (1,y)).val := by
  let f := U.subtype.comp e.toMonoidHom
  intro a ha b hb
  obtain ⟨⟨u,v⟩,h₁⟩ := e.surjective ⟨a,ha⟩
  obtain ⟨⟨r,s⟩,h₂⟩ := e.surjective ⟨b,hb⟩
  have he : Commute (MulAut.conj (u,v) (x,1)) (MulAut.conj (r,s) (1,y)) := by
    rw [Commute,SemiconjBy]; simp [MulAut.conj_apply]
  have he' := he.map f
  simp only [MulAut.conj_apply,map_mul,map_inv] at he'
  simpa only [f,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,h₁,h₂,Subgroup.subtype_apply,
    MulAut.conj_apply] using he'

include hd hp hi hJ hu in
lemma left_trivial (e : H × L ≃* U) {y : L} (hy : p (e (1,y)).val.right ≠ 1)
    (ha : α (e (1,y)).val.right ≠ 1) {v : P} (hv : ∀ a, α v a = a ^ 2) :
    Subsingleton H := by
  have eq (x : H) := cross_zero hd hp hi hJ hu (across_parts e x y) hy ha
  have he (x : H) : (e (x,1)).val = 1 := by
    apply center (U:=U) hv (eq x)
    intro w hw
    obtain ⟨⟨r,s⟩,h⟩ := e.surjective ⟨w,hw⟩
    have hh : w = (e (r,1)).val * (e (1,s)).val := by
      rw [← Subgroup.coe_mul,← map_mul]; simp [h]
    rw [hh]
    exact (show Commute (e (r,1)).val (e (x,1)).val from
      congrArg Subtype.val (fibre_commute U (eq r) (eq x))).mul_left (across_parts e x s).comm.symm
  exact ⟨fun x z => congrArg Prod.fst (e.injective (Subtype.ext ((he x).trans (he z).symm)))⟩

include hd hp hi hJ hu in
theorem indecomposable {v : P} (hv : ∀ a, α v a = a ^ 2)
    (hn : ∀ W : Subgroup P, [W.FiniteIndex] → ∃ w ∈ W, ∀ u, α w ≠ d u) :
    Indecomposable (Ext α) := by
  intro U _ H L _ _ e
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := hn (down U).range
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective w
  have hdw : down U (e (x,y)) = (e (x,1)).val.right * (e (1,y)).val.right := by
    change down U _ = down U (e (x,1)) * down U (e (1,y))
    rw [← map_mul,← map_mul]; simp
  rw [hdw,map_mul] at hw
  rcases cross_base hp hi (across_parts e x y) with hx|hy
  · left
    exact left_trivial hd hp hi hJ hu e (y:=y)
      (fun he => hw (t (e (x,1)).val.right * t (e (1,y)).val.right) (by rw [hu _ hx,hu _ he,← map_mul]))
      (fun he => hw (t (e (x,1)).val.right) (by rw [hu _ hx,he,mul_one])) hv
  · right
    exact left_trivial hd hp hi hJ hu ((MulEquiv.prodComm : L × H ≃* H × L).trans e) (y:=x)
      (fun he => by change p (e (x,1)).val.right = 1 at he; exact hw (t (e (x,1)).val.right * t (e (1,y)).val.right) (by rw [hu _ hy,hu _ he,← map_mul]))
      (fun he => by change α (e (x,1)).val.right = 1 at he; exact hw (t (e (1,y)).val.right) (by rw [hu _ hy,he,one_mul])) hv

end ProfiniteFibres.Dilation
