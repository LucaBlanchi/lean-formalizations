module
public import Proofs.Pencil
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

variable (F : D.G d ≃* D.G e)
def Inter (x y : K) : Prop :=
  ∀ v, induced F (inc p x • v) = inc p y • induced F v
theorem Inter.add {x y x' y' : K} (h : Inter F x y) (h' : Inter F x' y') : Inter F (x+x') (y+y') := by
  intro v
  rw [map_add,map_add,add_smul,add_smul,map_add,h,h']
theorem Inter.mul {x y x' y' : K} (h : Inter F x y) (h' : Inter F x' y') : Inter F (x*x') (y*y') := by
  intro v
  rw [show inc p (x*x') = inc p x * up p x' by simp, mul_smul,h,
    show inc p (y*y') = up p y * inc p y' by simp, mul_smul,← h',
    show inc p x' = p • up p x' from rfl,smul_assoc,map_nsmul,smul_comm (up p y),
    ←smul_assoc]
  rfl
theorem Inter.unique {x y z : K} (h : Inter F x y) (h' : Inter F x z) : y = z := by
  obtain ⟨v,hv⟩ := ind_surj F (1,0)
  have he := (h v).symm.trans (h' v)
  rw [hv] at he
  exact inc_inj (p := p) (by simpa using congrArg Prod.fst he : inc p y = inc p z)
theorem Inter.zero : Inter F 0 0 := by intro; simp
theorem Inter.one : Inter F 1 1 := by
  intro v
  rw [show inc p (1 : K) = p • 1 by rw [← red_up (p := p) (1 : K),inc_red,map_one],
    smul_assoc,one_smul,map_nsmul,smul_assoc,one_smul]

theorem σ_exists {y : K} (h : Inter F D.α y) :
    ∃ σ : K ≃ₐ[ZMod p] K, (∀ x, Inter F x (σ x)) ∧ σ D.α = y := by
  have H (x : K) : ∃ t, Inter F x t := by
    let A : AddSubgroup K :=
      { carrier := {x | ∃ t, Inter F x t}
        zero_mem' := ⟨0,Inter.zero F⟩
        add_mem' := by
          rintro x x' ⟨t,ht⟩ ⟨t',ht'⟩
          exact ⟨t+t',Inter.add F ht ht'⟩
        neg_mem' := by
          rintro x ⟨t,ht⟩
          exact ⟨-t,fun v => by rw [map_neg,map_neg,neg_smul,neg_smul,map_neg,ht]⟩ }
    have hp (m : ℕ) : Inter F (D.α ^ m) (y ^ m) := by
      induction m with
      | zero => simpa using Inter.one F
      | succ m ih => rw [pow_succ,pow_succ]; exact Inter.mul F ih h
    let M := AddSubgroup.toZModSubmodule p A
    change x ∈ M
    rw [← D.B.basis.sum_repr x]
    exact M.sum_mem fun i _ => M.smul_mem _ (by rw [D.B.basis_eq_pow]; exact ⟨_,hp _⟩)
  choose s hs using H
  let L : K →+* K :=
    { toFun := s
      map_one' := Inter.unique F (hs _) (Inter.one F)
      map_zero' := Inter.unique F (hs _) (Inter.zero F)
      map_add' := fun x z => Inter.unique F (hs _) (Inter.add F (hs x) (hs z))
      map_mul' := fun x z => Inter.unique F (hs _) (Inter.mul F (hs x) (hs z)) }
  let A : K →ₐ[ZMod p] K :=
    { L with
      commutes' := fun r => by
        change L _ = _
        rw [← ZMod.natCast_zmod_val r,map_natCast,map_natCast] }
  exact ⟨AlgEquiv.ofBijective A ⟨A.injective, Finite.surjective_of_injective A.injective⟩,hs,
    Inter.unique F (hs _) h⟩

