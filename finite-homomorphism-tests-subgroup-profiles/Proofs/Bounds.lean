module
public import Proofs.Profile
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

omit [Finite G] in theorem more {m n : ℕ} (h : m ≤ n) (x : Fin m → G) :
    ∃ y : Fin n → G, (FreeGroup.lift x).range ≤ (FreeGroup.lift y).range := by
  let e := Fin.castLE h
  let y := Function.extend e x (fun _ => 1)
  have he : Function.Injective e := Fin.castLE_injective h
  have eq : FreeGroup.lift x = (FreeGroup.lift y).comp
      (FreeGroup.lift (fun i => FreeGroup.of (e i))) := by
    apply FreeGroup.ext_hom; intro i
    simp [y,he.extend_apply]
  refine ⟨y,?_⟩
  rw [eq]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,rfl⟩

omit [Finite G] [Finite H] in theorem mono {m n : ℕ} (h : m ≤ n) (p : Profiles n G H) : Profiles m G H := by
  intro T i j e
  obtain ⟨x,hx⟩ := e
  obtain ⟨y,k⟩ := more h x
  rw [MonoidHom.range_eq_top.mpr hx] at k
  exact p T ⟨y, MonoidHom.range_eq_top.mp (top_unique k)⟩

theorem enough (G : Type) [Group G] [Finite G] (n : ℕ) :
    ∃ x : Fin n → G, (FreeGroup.lift x).range = ⊤ ∨ 2^n ≤ Nat.card (FreeGroup.lift x).range := by
  induction n with
  | zero => exact ⟨fun _ => 1,.inr (by rw [pow_zero]; exact Nat.card_pos)⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    let P := (FreeGroup.lift x).range
    obtain ⟨a,ha⟩ : ∃ a : G, P = ⊤ ∨ a ∉ P := by
      by_cases k : P = ⊤
      · exact ⟨1,.inl k⟩
      by_contra! e
      exact k (top_unique fun g _ => (e g).2)
    let y : Fin (n+1) → G := Fin.cons a x
    let Q := (FreeGroup.lift y).range
    have le : P ≤ Q := by
      have eq : FreeGroup.lift x = (FreeGroup.lift y).comp
          (FreeGroup.lift (fun i : Fin n => FreeGroup.of i.succ)) := by
        apply FreeGroup.ext_hom; intro i; simp [y]
      unfold P; rw [eq]
      rintro _ ⟨g,rfl⟩
      exact ⟨_,rfl⟩
    refine ⟨y,?_⟩
    by_cases h : P = ⊤
    · exact .inl (top_unique (h ▸ le))
    have ka : a ∈ Q := ⟨FreeGroup.of 0,by simp [y]⟩
    have lt : P < Q := lt_of_le_not_ge le (fun k => (ha.resolve_left h) (k ka))
    have c := Subgroup.card_lt_of_lt lt
    obtain ⟨b,hb⟩ := Subgroup.card_dvd_of_le le
    have p : 2 ≤ b := by
      rw [hb] at c
      by_contra! l; interval_cases b <;> simp at c
    right
    change 2^(n+1) ≤ Nat.card Q
    rw [hb,pow_succ]
    exact Nat.mul_le_mul (hx.resolve_left h) p

theorem determined (n : ℕ) (g : Nat.card G = 2^n) (h : Nat.card H = 2^n)
    (p : Profiles n G H) : Nonempty (G ≃* H) := by
  obtain ⟨x,hx⟩ := enough G n
  have t := hx.elim id fun z => Subgroup.eq_top_of_card_eq _
    (le_antisymm (Subgroup.card_le_card_group _) (g ▸ z))
  have eq := p G ⟨x,MonoidHom.range_eq_top.mp t⟩
  have u : Nonempty (Copies G G) := ⟨⊤,⟨Subgroup.topEquiv.symm⟩⟩
  have pos : 0 < Nat.card (Copies G H) := eq ▸ Nat.card_pos
  obtain ⟨P,⟨f⟩⟩ := Nat.card_pos_iff.mp pos |>.1
  have ep : P = ⊤ := P.eq_top_of_card_eq
    ((Nat.card_congr f.toEquiv).symm.trans (g.trans h.symm))
  subst P
  exact ⟨f.trans Subgroup.topEquiv⟩

theorem obstruction (l k : ℕ) (h : 7 ≤ l) (hk : k < (l+1)/2) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Fintype G) (_ : Fintype H),
      Fintype.card G = 2^l ∧ Fintype.card H = 2^l ∧ IsEmpty (G ≃* H) ∧ Profiles k G H := by
  obtain ⟨G,H,i,j,m,n,x,y,z,p,_⟩ := binary l h
  exact ⟨G,H,i,j,m,n,x,y,z,mono (by omega) p⟩
end TwoProfiles
