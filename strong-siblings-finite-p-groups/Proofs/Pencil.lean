module
public import Proofs.Rigidity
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
def centerMap : Z p →+ Z p :=
  ⟨⟨fun z => (F (cen D d z)).z,by simp⟩,
    fun z t => by simp [map_cen]⟩

theorem cen_surj : Function.Surjective (centerMap F) := by
  intro z
  refine ⟨(F.symm (cen D e z)).z,?_⟩
  have H : cen D d (F.symm (cen D e z)).z = F.symm (cen D e z) := G.ext (map_cen _ _).symm rfl
  change (F _).z = z
  rw [H,F.apply_symm_apply,cen_z]

theorem natural (x : R p) : ∃ n : ℕ, x = n := by
  obtain ⟨n,rfl⟩ := (TruncatedWittVector.zmodEquivTrunc p 2).surjective x
  exact ⟨n.val,by rw [← map_natCast (TruncatedWittVector.zmodEquivTrunc p 2),
    ZMod.natCast_zmod_val]⟩

theorem cen_desc :
    ∃ a b c r : ℕ, ∀ z, centerMap F z =
      (a • z.1 + b • z.2,c • z.1 + r • z.2) := by
  obtain ⟨a,ha⟩ := natural (centerMap F (1,0)).1
  obtain ⟨b,hb⟩ := natural (centerMap F (0,1)).1
  obtain ⟨c,hc⟩ := natural (centerMap F (1,0)).2
  obtain ⟨r,hr⟩ := natural (centerMap F (0,1)).2
  refine ⟨a,b,c,r,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨i,rfl⟩ := natural x
  obtain ⟨j,rfl⟩ := natural y
  have hh : ((i : R p),(j : R p)) = i • ((1,0) : Z p) + j • ((0,1) : Z p) := by
    apply Prod.ext <;> simp
  conv_lhs => rw [hh,map_add,map_nsmul,map_nsmul]
  apply Prod.ext <;> simp [ha,hb,hc,hr,mul_comm]

theorem center_b (x y : V p K) :
    centerMap F (D.b d x y) = D.b e (induced F x) (induced F y) := by
  have H := congrArg F (comm (raw x) (raw y))
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,comm] at H
  exact congrArg G.z H.symm

theorem ind_inverse (x : V p K) : induced F (induced F.symm x) = x := by
  change (F (raw (F.symm (raw x)).v)).v = _
  rw [vF,F.apply_symm_apply,raw_v]

theorem b_coeff (a b : ℕ) (x y : V p K) :
    (D.b d (((a : W p K) + b*D.u d) • x) y).1 =
      a • (D.b d x y).1 + b • (D.b d x y).2 := by
  rw [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
    ← D.b_u d x y]
  let T : V p K →+ Z p :=
    ⟨⟨fun x => D.b d x y,by simp [Data.b]⟩,by intros; simp only [Data.b,add_c,c_add]; abel⟩
  exact congrArg Prod.fst (show T (a • x+b • (D.u d • x)) = a • T x + b • T (D.u d • x)
    by rw [map_add,map_nsmul,map_nsmul])

theorem pencil :
    ∃ a b c r : ℕ, (a : K) + b*D.α ≠ 0 ∧
    ∀ x : V p K, ((a : W p K)+b*D.u d) • induced F.symm (D.u e • x) =
        ((c : W p K)+r*D.u d) • induced F.symm x := by
  obtain ⟨a,b,c,r,h⟩ := cen_desc F
  refine ⟨a,b,c,r,?_,?_⟩
  · intro hn
    obtain ⟨ha,hb⟩ := D.not_base (a : ZMod p) (b : ZMod p) (by simpa using hn)
    obtain ⟨z,hz⟩ := cen_surj F (1,0)
    rw [h] at hz
    have H := congrArg (red p) (congrArg Prod.fst hz)
    simp [ha,hb] at H
  intro x
  apply D.b_sep d
  intro y
  have H (z : V p K) := (h (D.b d (induced F.symm z) y)).symm.trans
    (center_b F (induced F.symm z) y)
  simp only [ind_inverse] at H
  rw [b_coeff,b_coeff]
  exact (congrArg Prod.fst (H (D.u e • x))).trans
    ((D.b_u e x _).trans (congrArg Prod.snd (H x)).symm)

