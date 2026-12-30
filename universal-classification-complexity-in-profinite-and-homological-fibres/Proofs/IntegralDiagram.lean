module

public import Proofs.QuotientLevels

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open CategoryTheory ProfiniteFibres.Dilation
def IntegralDiagram {G H I : Type} [Group G] [Group H] (e : Hat G ≅ Hat H)
    (L : I → Subgroup H) :=
  ∃ (D E : Type) (_ : Group D) (_ : Group E) (p : G →* D) (p' : H →* D)
    (s : G →* E) (s' : H →* E) (u : E →* D) (V : I → Subgroup D) (b : G ≃ H),
    Function.Surjective s ∧ Function.Surjective s' ∧ Function.Surjective u ∧
    (∀ x, u (s x) = p x) ∧ (∀ y, u (s' y) = p' y) ∧
    (∀ x, s x = s' (b x)) ∧ Bounded.IsometricComparison p ∧ Bounded.IsometricComparison p' ∧
    Bounded.Relative p ∧ Bounded.Relative p' ∧
    ∀ i, (V i).FiniteIndex ∧ ((V i).comap p).FiniteIndex ∧ L i = (V i).comap p' ∧
      (∀ x, Matched e (L i) x ↔ x ∈ (V i).comap p) ∧
      Comparison p u (V i) ∧ Comparison p' u (V i) ∧ Bounded.Preserves ((V i).comap p) (L i) b
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D I : Type} [Group D] [Finite I] {β : B →* MulAut A}
  {q : B →* D} {e : Hat (Ext α) ≅ Hat (Ext β)}

theorem integral_diagram [IsMulTorsionFree A] (h : Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2) (hb : ∀ a, β w a = a^2)
    (ht : Tower.Approximates q α β e) (L : I → Subgroup (Ext β)) [∀ i, (L i).FiniteIndex] :
    IntegralDiagram e L := by
  obtain ⟨N,hN,hL⟩ := width L
  obtain ⟨m,n,hn,hr⟩ := stages h hN
  obtain ⟨b,_,hmatch,hb'⟩ := fine h ht L hn
  have bn : ChangeMod α β n b := hb'
  have bm : ChangeMod α β m b := fun x y => fibreMod_le hr.right (hb' x y)
  let p := substitute bm
  let s := substitute bn
  let p' := reduce β m
  let s' := reduce β n
  let u := QuotientGroup.map (fibreMod β n) (fibreMod β m) (MonoidHom.id _)
    (fibreMod_le hr.right)
  have he (x) : u (s x) = p x := rfl
  have he' (x) : u (s' x) = p' x := rfl
  have hp := ambient_substitute bm
  have hp' := ambient_reduce β m
  have hs := ambient_substitute bn
  have hs' := ambient_reduce β n
  have hu : Function.Surjective u := by
    intro x; obtain ⟨a,rfl⟩ := hp.1 x; exact ⟨s a,rfl⟩
  have hc := compare_right α hp.1 (fun g hg => (fibreMod_mem.mp ((hp.2 g).mp hg)).1)
  have hc' := compare_right β hp'.1 (fun g hg => (fibreMod_mem.mp ((hp'.2 g).mp hg)).1)
  refine ⟨_,_,_,_,p,p',s,s',u,fun i => (L i).map p',bijection α β b,hs.1,hs'.1,hu,
    he,he',fun _ => rfl,hc,hc',Bounded.relative hc,Bounded.relative hc',?_⟩
  intro i
  let V := (L i).map p'
  have hv : V.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ hp'.1
  have hl : L i = V.comap p' := (Subgroup.comap_map_eq_self (by
    intro x hx
    exact (hL i).1 (fibreMod_le hr.left ((hp'.2 _).mp hx)))).symm
  have hx (x) : x ∈ V.comap p ↔ change α β b x ∈ L i := by rw [hl]; rfl
  refine ⟨hv,inferInstance,hl,fun x => (hmatch i x).trans (hx x).symm,?_,?_,
    preserves ⟨w,ha⟩ ⟨w,hb⟩ b hx⟩
  · exact cover_comparison h hw ha hp hs he V (change_wide (hL i) bm _ hl) hr
  exact cover_comparison h hw hb hp' hs' he' V (hl ▸ hL i) hr

end ProfiniteFibres.Ordinary
