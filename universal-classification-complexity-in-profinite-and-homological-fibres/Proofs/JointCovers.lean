module

public import Proofs.JointAlignment
public import Proofs.ChainDiagrams

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]
def Approximates {A B D : Type} [CommGroup A] [Group B] [Group D] (q : B →* D)
    (α β : B →* MulAut A) (e : Hat (Ext α) ≅ Hat (Ext β)) :=
  ∀ (I : Type) [Finite I] (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex],
    ∃ b : B ≃* B, (∀ v, q (b v) = q v) ∧
      ∀ i, (∀ g, Matched e (L i) g ↔ change α β b g ∈ L i) ∧
        ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ (L i).normalCore

def Joint (q : B →* D) (α β : B →* MulAut A) {U : ℕ → Subgroup A}
    (hu : ∀ i, Uniform (U i)) (V : ℕ → Subgroup B) :=
  ∃ e : Hat (Ext α) ≅ Hat (Ext β),
    (∀ m n (W : Subgroup D) [W.FiniteIndex] (g : Ext α),
      Matched e (slice β (hu m) (V n ⊓ W.comap q)) g ↔
        g ∈ slice α (hu m) (V n ⊓ W.comap q)) ∧ Approximates q α β e ∧
    ∀ (I : Type) [Finite I] (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex],
      Common e L ∧ ∃ (M : I → Subgroup (Ext α)) (f : Ext α ≃ Ext β), ∀ i,
        (M i).FiniteIndex ∧ (∀ x, x ∈ M i ↔ Matched e (L i) x) ∧ Preserves (M i) (L i) f

theorem matched_joint {q : B →* D} {α β : B →* MulAut A}
    {U : ℕ → Subgroup A} {V : ℕ → Subgroup B}
    (hu : ∀ i, Uniform (U i)) (hU : Farber U) (hV : Farber V)
    [Group.FG B] (hα : ∃ v, ∀ a, α v a = a^2) (hβ : ∃ v, ∀ a, β v a = a^2)
    {ι : Type} {u : Ultrafilter ι} {b : ι → B ≃* B}
    (h : Agrees α β u b) (hq : ∀ i g, q (b i g) = q g)
    (ht : ∀ n, ∀ᶠ i in (u : Filter ι), ∀ g, b i g ∈ V n ↔ g ∈ V n) :
    Joint q α β hu V := by
  let c := Dilation.consistent α β u b h
  let c' := Dilation.consistent _ _ _ _ (agrees_inverse α β u b h)
  let e : Hat (Ext α) ≅ Hat (Ext β) :=
    ⟨c.extend,c'.extend,c.inverse c' (by intro i x; simp [change]),
      c'.inverse c (by intro i x; simp [change])⟩
  have hA : Approximates q α β e := by
    intro I _ L _
    have hL (i : I) : ∀ᶠ j in (u : Filter ι), ∀ g k,
        change α β (b j) (g*k) * (change α β (b j) g * change α β (b j) k)⁻¹ ∈
          (L i).normalCore := by
      let N := (L i).normalCore
      let p := QuotientGroup.mk' N
      obtain ⟨φ,hφ⟩ := c _ p
      filter_upwards [hφ] with j hj g k
      apply (QuotientGroup.eq_one_iff _).mp
      change p _ = 1
      rw [map_mul,map_inv,map_mul,hj,hj,hj,map_mul,mul_inv_cancel]
    obtain ⟨j,hj,he⟩ := ((all_covers c L).and (eventually_all.mpr hL)).exists
    exact ⟨b j,hq j,fun i => ⟨hj i,he i⟩⟩
  refine ⟨e,?_,hA,?_⟩
  · intro m n W _ g
    have := hU.2.2.1 m
    have := hV.2.2.1 n
    have := slice_finite β (hu m) (V n ⊓ W.comap q)
    obtain ⟨i,hi,he⟩ := ((cover c (slice β (hu m) (V n ⊓ W.comap q))).and (ht n)).exists
    apply (hi g).trans
    change (g.left ∈ U m ∧ b i g.right ∈ V n ∧ q (b i g.right) ∈ W) ↔ _
    rw [hq,he]; rfl
  intro I _ L _
  obtain ⟨a,_,hh⟩ := hA I L
  have hc := common_of_change α β e L a hh
  refine ⟨hc,?_⟩
  obtain ⟨R,_,p,p',W,_,_,_,_,hW⟩ := hc
  refine ⟨fun i => (W i).comap p,bijection α β a,?_⟩
  intro i
  have := (hW i).2.1
  exact ⟨this,fun x => ((hW i).2.2.2 x).symm,preserves hα hβ a
    (fun x => ((hW i).2.2.2 x).symm.trans ((hh i).1 x))⟩

end ProfiniteFibres.Tower
