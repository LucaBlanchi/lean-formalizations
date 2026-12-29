module
public import Proofs.Kernels
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

abbrev FreeMet := P ⧸ D₂
abbrev dmap := QuotientGroup.mk' D₂
abbrev Phase := D₁.map dmap
instance : CommGroup Phase := {
  (inferInstance : Group Phase) with
  mul_comm := by
    rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    apply Subtype.ext
    change dmap x * dmap y = dmap y * dmap x
    rw [←commutatorElement_eq_one_iff_mul_comm,←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator hx hy) }

theorem ha₁ : a ∈ D₁ :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top X) (Subgroup.mem_top Y)

theorem hatom (z : P) : cj z a ∈ D₁ := (derivedSeries_normal P 1).conj_mem _ ha₁ z

abbrev Plane := ℤ × ℤ
def index (w : P) : Plane := (i w,j w)
def pick (v : Plane) := X^v.1 * Y^v.2
theorem picked (v : Plane) : index (pick v) = v := by
  unfold pick index
  rw [i_mul,j_mul,i_pow,j_pow,i_pow,j_pow]
  simp

def standard (v : Plane) : Phase := ⟨dmap (cj (pick v) a),_,hatom _,rfl⟩

theorem standard_eq (z : P) : (standard (index z) : FreeMet) = dmap (cj z a) := by
  let v := pick (index z)
  have he : index v = index z := picked _
  have h : v⁻¹*z ∈ D₁ := by
    have h1 : i v = i z := congrArg Prod.fst he
    have h2 : j v = j z := congrArg Prod.snd he
    rw [coord_mem,i_mul,j_mul,←zpow_neg_one v,i_pow,j_pow,h1,h2]
    simp
  have hc : dmap ⁅v⁻¹*z,a⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator h ha₁)
  have eq : cj z a = v * ⁅v⁻¹*z,a⁆ * a * v⁻¹ := by unfold cj;rw [commutatorElement_def];group
  rw [eq,map_mul,map_mul,map_mul,hc,mul_one]
  change dmap (v*a*v⁻¹) = _
  rw [map_mul,map_mul]

abbrev Record := Plane →₀ ℤ
def encode : Record →+ Additive Phase :=
  Finsupp.liftAddHom (M:=ℤ) (N:=Additive Phase) fun v => zmultiplesHom (Additive Phase) (Additive.ofMul (standard v))

def output (c : Record) : FreeMet := (encode c).toMul.val

theorem output_add (c d : Record) : output (c+d) = output c * output d := by
  unfold output;rw [map_add];rfl
theorem output_neg (c : Record) : output (-c) = (output c)⁻¹ := by
  unfold output;rw [map_neg];rfl
theorem output_zero : output 0 = 1 := by unfold output;rw [map_zero];rfl
theorem output_atom (z : P) : output (Finsupp.single (index z) 1) = dmap (cj z a) := by
  unfold output encode
  rw [Finsupp.liftAddHom_apply_single]
  change (Additive.toMul ((1:ℤ) • (Additive.ofMul (standard (index z))))).val = _
  rw [one_zsmul]; exact standard_eq z

end FiniteResidual
