module

public import Proofs.Normal
public import Proofs.Countable

/- Alternate targeted cyclic refinements with normal refinements
through all neighbourhoods in the pro-p topology. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid Filter Topology

variable {p n : ℕ} [hp : Fact p.Prime] {B : Roles p → Type} [∀ i, Group (B i)]

def Tower (p : ℕ) {Γ : Type} [Group Γ] (N H : ℕ → Subgroup Γ) :=
  Cofinal p N ∧ Antitone N ∧ Antitone H ∧
  ∀ i, Basic p (N i) ∧ IsOpenP p (H i) ∧ H i ≤ N i ∧ N (i+1) ≤ H i ∧
    (H i).relIndex (N i) = p ∧ ¬(H i).Normal

lemma step {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (x y : ℤ_[p]) (hy : PrincipalUnit y)
    {K R : Subgroup (CoprodI B)} (hk : IsOpenP p K) (hr : Basic p R) (n : ℕ) :
    ∃ (H : {H : Subgroup (CoprodI B) // IsOpenP p H}) (N : Subgroup (CoprodI B)),
    Basic p N ∧ H.val ≤ N ∧ N ≤ K ∧ N ≤ R ∧ H.val.relIndex N = p ∧ ¬H.val.Normal ∧
    PadicInt.toZModPow (n+1) (Btwo H.val : ℤ_[p]) = PadicInt.toZModPow (n+1) x ∧
    PadicInt.toZModPow (n+1) (Ttwo φ H.val : ℤ_[p]) = PadicInt.toZModPow (n+1) y := by
  obtain ⟨L,hl,hlk⟩ := hk
  let N := (L ⊓ R) ⊓ (coordinate p (n+1+1) φ).ker
  have hn : Basic p N := (hl.inf hr).inf (coordinate_kernel _ _ _)
  have := hn.1
  have hd := statistics_deep hφ hn (show N ≤ (coordinate p (n+1+1) φ).ker from inf_le_right)
  obtain ⟨r,hsmall,hb,ht⟩ := finite_pair _ hd x y hy
  obtain ⟨H,ho,hN,hrel,hnot,hb',ht'⟩ := realize_cut hφ hn hd hsmall
  exact ⟨⟨H,ho⟩,N,hn,hN,inf_le_left.trans (inf_le_left.trans hlk),
    inf_le_left.trans inf_le_right,hrel,hnot,by simpa only [hb'],by simpa only [ht']⟩

theorem varying_proof [∀ i, Group.FG (B i)] {φ : ∀ i, Height (B i)}
    (hφ : ∀ i, Function.Surjective (φ i)) (x y : ℕ → ℤ_[p]) (hy : ∀ i, PrincipalUnit (y i)) :
    ∃ N H : ℕ → Subgroup (CoprodI B), Tower p N H ∧ ∀ i,
      PadicInt.toZModPow (i+1) (Btwo (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (x i) ∧
      PadicInt.toZModPow (i+1) (Ttwo φ (H i) : ℤ_[p]) = PadicInt.toZModPow (i+1) (y i) := by
  obtain ⟨R,hR⟩ := all_basics p B
  have hr (i : ℕ) : Basic p (R i) := (hR _).mpr ⟨i,rfl⟩
  let S := {H : Subgroup (CoprodI B) // IsOpenP p H}
  choose nextN normal h using fun (i : ℕ) (H : S) => step hφ (x i) (y i) (hy i) H.property (hr i) i
  let K : ℕ → S := Nat.rec (motive := fun _ => S)
    ⟨⊤, ⊤, Basic.top p, le_rfl⟩ nextN
  let N (i : ℕ) := normal i (K i)
  let H (i : ℕ) := (K (i+1)).val
  have a (i : ℕ) : H i ≤ N i := (h i (K i)).2.1
  have b (i : ℕ) : N (i+1) ≤ H i := (h (i+1) (K (i+1))).2.2.1
  have hn : Antitone N := antitone_nat_of_succ_le fun i => (b i).trans (a i)
  have hh : Antitone H := antitone_nat_of_succ_le fun i => (a (i+1)).trans (b i)
  refine ⟨N,H,⟨?_,hn,hh,?_⟩,fun i => (h i (K i)).2.2.2.2.2.2⟩
  · intro L hl
    obtain ⟨j,rfl⟩ := (hR L).mp hl
    exact (eventually_ge_atTop j).mono fun _ he => (hn he).trans (h j (K j)).2.2.2.1
  · intro i
    obtain ⟨hi,-,-,-,he,hne,-⟩ := h i (K i)
    exact ⟨hi,(K (i+1)).property,a i,b i,he,hne⟩

theorem tower_proof [∀ i, Group.FG (B i)] {φ : ∀ i, Height (B i)}
    (hφ : ∀ i, Function.Surjective (φ i)) (x y : ℤ_[p]) :
    (∃ N H : ℕ → Subgroup (CoprodI B), Tower p N H ∧
      Tendsto (fun i => (Btwo (H i) : ℤ_[p])) atTop (𝓝 x) ∧
      Tendsto (fun i => (Ttwo φ (H i) : ℤ_[p])) atTop (𝓝 y)) ↔ PrincipalUnit y := by
  constructor
  · rintro ⟨N,H,ha,-,ht⟩
    exact principal_limit (fun i => T_principal φ (ha.2.2.2 i).2.1) ht
  · intro hy
    obtain ⟨N,H,ha,h⟩ := varying_proof hφ (fun _ => x) (fun _ => y) (fun _ => hy)
    exact ⟨N,H,ha,reaches fun i => (h i).1,reaches fun i => (h i).2⟩

end NonNormalTower
