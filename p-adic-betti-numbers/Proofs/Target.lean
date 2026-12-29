module

public import Proofs.Group
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical

variable {p M : ℕ} [hp : Fact p.Prime]

def gridEquiv (p M : ℕ) : G p M ≃ ZMod (p^M) × ZMod (p^M) :=
  ⟨fun g => (g.x,g.y),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (G p M) := Fintype.ofEquiv _ (gridEquiv p M).symm

theorem card_G : Fintype.card (G p M) = p^M * p^M := by
  rw [Fintype.card_congr (gridEquiv p M),Fintype.card_prod,ZMod.card]

/-- Coordinates on the compact affine group. -/
@[ext] structure Target (p : ℕ) [Fact p.Prime] where
  x : ℤ_[p]
  y : ℤ_[p]

namespace Target

def factor (x : ℤ_[p]) := 1 + (p:ℤ_[p])^2*x

theorem factor_unit (x : ℤ_[p]) : IsUnit (factor x) := by
  by_contra hn
  have h := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
  have e : (p : ℤ_[p]) ∣ (p:ℤ_[p])^2*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact PadicInt.irreducible_p.not_dvd_isUnit isUnit_one ((dvd_add_left e).mp h)

instance : One (Target p) := ⟨⟨0,0⟩⟩
instance : Mul (Target p) := ⟨fun g f => ⟨g.x + factor g.x * f.x,g.y + factor g.x * f.y⟩⟩
instance : Inv (Target p) := ⟨fun g =>
  let t := ↑(factor_unit g.x).unit⁻¹
  ⟨t * (-g.x),t * (-g.y)⟩⟩

theorem mulx (a b : Target p) : (a*b).x = a.x + factor a.x*b.x := rfl
theorem muly (a b : Target p) : (a*b).y = a.y + factor a.x*b.y := rfl
theorem oneT : (1 : Target p) = ⟨0,0⟩ := rfl
theorem invT (g : Target p) : g⁻¹ = ⟨↑(factor_unit g.x).unit⁻¹ * (-g.x),
    ↑(factor_unit g.x).unit⁻¹ * (-g.y)⟩ := rfl

instance : Group (Target p) :=
  Group.ofRightAxioms
    (by intro a b c; ext <;> simp only [mulx,muly,factor] <;> ring)
    (by intro a; ext <;> simp [mulx,muly,oneT])
    (by
      intro a
      have e : factor a.x * ↑(factor_unit a.x).unit⁻¹ = 1 :=
        Units.mul_inv (factor_unit a.x).unit
      ext <;> simp [mulx,muly,invT,oneT,← mul_assoc,e])

def red (M : ℕ) : Target p →* G p M where
  toFun g := ⟨PadicInt.toZModPow M g.x,PadicInt.toZModPow M g.y⟩
  map_mul' a b := by
    ext <;> simp [mulx,muly,Affine.mulx,Affine.muly,scale,factor]
  map_one' := by simp [oneT,idG]

theorem red_surjective (M : ℕ) : Function.Surjective (red (p := p) M) := by
  intro g
  refine ⟨⟨g.x.val,g.y.val⟩,?_⟩
  ext <;> simp [red]

def coords : Target p ≃ ℤ_[p] × ℤ_[p] :=
  ⟨fun g => (g.x,g.y),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : MetricSpace (Target p) := MetricSpace.induced coords coords.injective inferInstance

def chart : Target p ≃ₜ ℤ_[p] × ℤ_[p] where
  toEquiv := coords
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace (Target p) := chart.symm.compactSpace

theorem congr_iff (M : ℕ) (g h : Target p) :
    red M g = red M h ↔ dist g h ≤ (p:ℝ)^(-(M : ℤ)) := by
  have e (x y : ℤ_[p]) :
      PadicInt.toZModPow M x = PadicInt.toZModPow M y ↔
      dist x y ≤ (p:ℝ)^(-(M : ℤ)) := by
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
  change G.mk _ _ = G.mk _ _ ↔ dist (coords g) (coords h) ≤ _
  rw [G.mk.injEq,Prod.dist_eq,max_le_iff,e,e]
  rfl

instance : IsTopologicalGroup (Target p) where
  continuous_mul := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨(p:ℝ)^(-(k : ℤ)),by have := hp.out.pos; positivity,fun y hy => lt_of_le_of_lt ?_ hk⟩
    rw [Prod.dist_eq,max_lt_iff] at hy
    rw [← congr_iff,map_mul,map_mul,(congr_iff k _ _).mpr hy.1.le,
      (congr_iff k _ _).mpr hy.2.le]
  continuous_inv := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨(p:ℝ)^(-(k : ℤ)),by have := hp.out.pos; positivity,fun y hy => lt_of_le_of_lt ?_ hk⟩
    rw [← congr_iff,map_inv,map_inv,(congr_iff k _ _).mpr hy.le]

theorem dense_of_surjective {Γ : Type} [Group Γ] (π : Γ →* Target p)
    (h : ∀ M, Function.Surjective ((red M).comp π)) : DenseRange π := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨g,hg⟩ := h k (red k x)
  exact ⟨g,lt_of_le_of_lt ((congr_iff k x (π g)).mp hg.symm) hk⟩

end Target

end PadicBetti.Affine
