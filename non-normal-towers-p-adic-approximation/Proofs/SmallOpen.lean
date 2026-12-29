module

public import Proofs.Neighbourhoods
public import Proofs.Transport
public import Proofs.Cyclic
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Compact groups with a dense finitely generated subgroup have
only finitely many open subgroups of any given index. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Set

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def DenseFG (E : Type) [Group E] [TopologicalSpace E] :=
  ∃ S : Finset E, Dense (Subgroup.closure (S : Set E) : Set E)

lemma open_le_of_dense {L M : Subgroup E} (lo : Open L) (mo : Open M)
    {A : Set E} (d : Dense A) (eq : ∀ x ∈ A, x ∈ L → x ∈ M) : L ≤ M := by
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hy'⟩ := d.exists_mem_open (IsOpen.inter lo mo.closed.isOpen_compl) ⟨x,hx,hn⟩
  exact hy'.2 (eq y hy hy'.1)

variable [c : CompactSpace E]
include c

lemma Open.index {L : Subgroup E} (lo : Open L) : L.FiniteIndex :=
  have : Finite (E ⧸ L) := Subgroup.quotient_finite_of_isOpen L lo
  L.finiteIndex_of_finite_quotient

lemma finite_opens (fg : DenseFG E) (n : ℕ) :
    {L : Subgroup E | Open L ∧ L.index = n}.Finite := by
  obtain ⟨S,dense⟩ := fg
  let T := {L : Subgroup E // Open L ∧ L.index = n}
  have idx : ∀ L : T, L.val.FiniteIndex := fun L => L.property.1.index
  let e (L : T) : (E ⧸ L.val) ≃ Fin n := Finite.equivFinOfCardEq L.property.2
  let ρ (L : T) : Motion E (Fin n) := (e L).permCongrHom.toMonoidHom.comp (cosets L.val)
  let x (L : T) := e L (↑(1:E))
  have base (L : T) (g : E) : g ∈ L.val ↔ ρ L g (x L) = x L := by
    change _ ↔ (e L).permCongr (cosets L.val g) (e L ↑(1:E)) = e L ↑(1:E)
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,(e L).injective.eq_iff]
    change g ∈ L.val ↔ ((↑(g*1) : E ⧸ L.val) = ↑(1:E))
    rw [eq_comm,QuotientGroup.eq,inv_one,one_mul,mul_one]
  let code := fun L : T => (x L,fun s : S => ρ L s.val)
  apply finite_coe_iff.mp
  apply Finite.of_injective code
  intro L M he
  have hx : x L = x M := congrArg Prod.fst he
  have on : Set.EqOn (ρ L) (ρ M) (S : Set E) := fun g hg => congrFun (congrArg Prod.snd he) ⟨g,hg⟩
  have same (g) (hg : g ∈ Subgroup.closure (S : Set E)) : g ∈ L.val ↔ g ∈ M.val := by
    rw [base,base,hx,MonoidHom.eqOn_closure on hg]
  exact Subtype.ext (le_antisymm
    (open_le_of_dense L.property.1 M.property.1 dense (fun g hg => (same _ hg).mp))
    (open_le_of_dense M.property.1 L.property.1 dense (fun g hg => (same _ hg).mpr)))

lemma finite_bounded (fg : DenseFG E) (n : ℕ) :
    {L : Subgroup E | Open L ∧ L.index ≤ n}.Finite := by
  apply ((Set.finite_Iic n).biUnion fun i _ => finite_opens fg i).subset
  exact fun L h => Set.mem_iUnion₂.mpr ⟨L.index,h.2,h.1,rfl⟩

lemma fixed_index_le {L H : Subgroup E} (ho : Open H)
    (fixes : (fixed (cosets L) H).Nonempty) : L.index ≤ H.index := by
  have := ho.index
  obtain ⟨x,hx⟩ := fixes
  have sub : H ≤ fix (cosets L) x := fun g hg => hx g hg
  have trans : ∀ y, ∃ g, cosets L g x = y := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    intro y
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨v*u⁻¹,show (↑(v*u⁻¹*u) : E ⧸ L) = ↑v by rw [inv_mul_cancel_right]⟩
  have eq := Nat.card_congr (cosetEquiv (cosets L) x trans).e
  rw [Subgroup.index_eq_card,←eq,←Subgroup.index_eq_card]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (Subgroup.index_dvd_of_le sub)

end NonNormalTower
