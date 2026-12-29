module
public import Proofs.Kernel
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

abbrev divisors (G : Type) [Group G] := {N : Subgroup G // N.Normal ∧ N ≠ ⊥}
instance divisorNormal {G : Type} [Group G] (N : divisors G) : N.val.Normal := N.property.1

theorem transfer (N : divisors (D.G d)) (e : K) :
    ∃ M : divisors (D.G e), (∀ x, x ∈ M.val ↔ changeLift D e d x ∈ N.val) ∧
      Nonempty ((D.G e ⧸ M.val) ≃* (D.G d ⧸ N.val)) := by
  obtain ⟨S,hS⟩ : ∃ S : EndK p K,
      (∀ x y, cen D d (D.err e d S x y) ∈ N.val) ∧
      ∀ x : D.G e, move D e d S 0 x ∈ N.val ↔ changeLift D e d x ∈ N.val := by
    by_cases h : ∀ w, low D d w ∈ N.val
    · refine ⟨0,fun x y => h _,fun x => ?_⟩
      rw [show move D e d 0 0 x = changeLift D e d x by ext1 <;> simp [shear]]
    obtain ⟨w,hw,hw'⟩ := low_inter N.property.2
    obtain ⟨S,hS⟩ := fix_line D e d hw
    refine ⟨S,?_,?_⟩
    · intro x y
      obtain ⟨a,ha⟩ := hS x y
      rw [ha]; exact line_mem hw' _
    · intro x
      by_cases hx : x.π = 0
      · rw [mv_P S 0 rfl hx]
      have hv (y : D.G d) (he : y.π = x.π) : y ∉ N.val := fun hy =>
        h (low_mem hy (fun ha => hx (he.symm.trans (by simp [π,ha]))))
      exact iff_of_false (hv _ (mv_π _ _ _)) (hv _ rfl)
  let f : D.G e →* (D.G d ⧸ N.val) :=
    { toFun := fun x => QuotientGroup.mk' N.val (move D e d S 0 x)
      map_one' := by rw [mv_P _ _ rfl π_one]; exact map_one (QuotientGroup.mk' N.val)
      map_mul' := by
        intro x y
        conv_rhs => rw [← map_mul (QuotientGroup.mk' N.val),mv_err,map_mul (QuotientGroup.mk' N.val),
          show QuotientGroup.mk' N.val (cen D d (D.err e d S x.π y.π)) = 1 from
            (QuotientGroup.eq_one_iff _).mpr (hS.1 _ _),mul_one] }
  have hf (x : D.G e) : x ∈ f.ker ↔ changeLift D e d x ∈ N.val :=
    (QuotientGroup.eq_one_iff _).trans (hS.2 x)
  have hn : f.ker ≠ ⊥ := by
    intro he
    apply N.property.2
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := (changeLift D e d).surjective y
    have H := (hf x).mpr hy
    rw [he,Subgroup.mem_bot] at H
    rw [H]; exact Subgroup.one_mem _
  exact ⟨⟨f.ker,inferInstance,hn⟩,hf,⟨QuotientGroup.quotientKerEquivOfSurjective f
    ((QuotientGroup.mk'_surjective N.val).comp (move D e d S 0).surjective)⟩⟩

theorem quotients (D : Data p K) (d e : K) :
    ∃ Q : divisors (D.G d) ≃ divisors (D.G e), ∀ N,
      Nonempty ((D.G d ⧸ N.val) ≃* (D.G e ⧸ (Q N).val)) := by
  choose F hF hi using fun N : divisors (D.G d) => transfer N e
  choose J hJ _ using fun N : divisors (D.G e) => transfer N d
  let Q : divisors (D.G d) ≃ divisors (D.G e) :=
    { toFun := F
      invFun := J
      left_inv := fun N => Subtype.ext (Subgroup.ext fun x => (hJ _ x).trans (hF N _))
      right_inv := fun N => Subtype.ext (Subgroup.ext fun x => (hF _ x).trans (hJ N _)) }
  exact ⟨Q,fun N => ⟨(hi N).some.symm⟩⟩

