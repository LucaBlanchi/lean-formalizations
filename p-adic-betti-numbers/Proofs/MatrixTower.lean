module

public import Proofs.Unipotent
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public noncomputable section

namespace PadicBetti.Power.Congruence

open Matrix

variable (p : ℕ) [hp : Fact p.Prime]

def base := free ((p:ℤ_[p])^2)
def closed := (base p).range.topologicalClosure

abbrev P := ↥(closed p)

instance compact : CompactSpace (P p) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have : CompactSpace (Two ℤ_[p]) := SpecialLinearGroup.isClosedEmbedding_val.compactSpace
  exact isCompact_iff_compactSpace.mp (base p).range.isClosed_topologicalClosure.isCompact

def densePair : FreeGroup Bool →* P p :=
  (base p).codRestrict (closed p) (fun x => subset_closure (show base p x ∈ (base p).range from ⟨x,rfl⟩))

lemma densePair_inj : Function.Injective (densePair p) := by
  intro x y he
  have h : base p x = base p y := congrArg Subtype.val he
  have h' : (3:ℤ) ≤ (p:ℤ)^2 := by have := hp.out.two_le; nlinarith
  apply free_cast (R:=ℤ_[p]) h'
  simpa only [base,Int.cast_pow,Int.cast_natCast] using h

def proj (n : ℕ) : Two ℤ_[p] →* Two (ZMod (p^n)) :=
  SpecialLinearGroup.map (PadicInt.toZModPow n)

lemma locally (n : ℕ) (g : Two ℤ_[p]) :
    IsOpen {x | proj p n x = proj p n g} := by
  let U (i j : Fin 2) := {y : ℤ_[p] | PadicInt.toZModPow n y = PadicInt.toZModPow n (g.val i j)}
  have hu (i j : Fin 2) : IsOpen (U i j) := by
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨(p:ℝ)^(-(n : ℤ)),zpow_pos (by exact_mod_cast hp.out.pos) _,?_⟩
    intro y hy
    have H := (Metric.mem_ball.mp hy).le
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero] at H
    exact H.trans hx
  have B : {x | proj p n x = proj p n g} =
      ⋂ i, ⋂ j, (fun x : Two ℤ_[p] => x.val i j) ⁻¹' U i j := by
    ext x; simp only [Set.mem_ofPred,Set.mem_iInter,Set.mem_preimage]
    exact ⟨fun h i j => congrArg (fun z : Two (ZMod (p^n)) => z.val i j) h,
      fun h => SpecialLinearGroup.ext (proj p n x) (proj p n g) h⟩
  rw [B]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (hu i j).preimage (by fun_prop)

def raw (n : ℕ) : P p →* Two (ZMod (p^n)) := (proj p n).comp (closed p).subtype
abbrev R (n : ℕ) := ↥(raw p n).range
def red (n : ℕ) : P p →* R p n := (raw p n).rangeRestrict

lemma red_pair (n : ℕ) : Function.Surjective ((red p n).comp (densePair p)) := by
  intro y
  obtain ⟨x,rfl⟩ := (raw p n).rangeRestrict_surjective y
  have hx : x.val ∈ closure (Set.range (base p)) := x.property
  obtain ⟨_,he,z,rfl⟩ := mem_closure_iff.mp hx _ (locally p n x.val) rfl
  exact ⟨z,Subtype.ext he⟩

lemma red_power (n : ℕ) (b : Bool) : red p n (densePair p (FreeGroup.of b)) ^ (p^n) = 1 := by
  rw [← map_pow]
  apply Subtype.ext
  change proj p n ((base p (FreeGroup.of b))^(p^n)) = 1
  rw [map_pow,base,free,FreeGroup.lift_apply_of,proj,u_map,u_pow]
  rw [ZMod.natCast_self,zero_mul,u_zero]

lemma injective_levels {x y : P p} (h : ∀ n, red p n x = red p n y) : x=y := by
  apply Subtype.ext
  apply SpecialLinearGroup.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg (fun z : R p n => z.val.val i j) (h n)

end PadicBetti.Power.Congruence
