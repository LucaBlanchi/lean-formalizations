module

public import Proofs.CubeInvariant
public import Proofs.OneEnd

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains

variable {G D : Type} [Group G] [Group D]
open Finsupp

def loop (x : G) : C G ℤ := single [1,x] 1 - single [1,1] 1

lemma loop_closed (x : G) : Closed 1 (loop x) := by
  constructor
  · simp [loop,simplex,crop,norm]
  unfold loop
  rw [map_sub,show 1 = 0+1 from rfl,bd_at,bd_at]
  simp [d_cons,head,simplex,crop,norm]

lemma loop_kernel (p : G →* D) {x : G} (h : p x = 1) : push ℤ p (loop x) = 0 := by
  simp [loop,h]

def edge {H : Type} [CommGroup H] (p : G →* H) : Raw G (Additive H)
  | [x,y] => .ofMul (p x⁻¹*p y)
  | _ => 0

lemma edge_cycle {H : Type} [CommGroup H] (p : G →* H) : Cycle 1 (edge p) := by
  have hp : Pure 2 (edge p) := by
    intro l hl; unfold edge; split
    · simp at hl
    rfl
  refine ⟨hp,?_,?_⟩
  · intro a; funext l
    by_cases h : l.length = 2
    · obtain ⟨x,y,rfl⟩ : ∃ x y, l = [x,y] := by
        rcases l with _|⟨x,_|⟨y,_|l⟩⟩ <;> simp_all
      change Additive.ofMul _ = Additive.ofMul _
      simp [mul_assoc]
    exact (hp.res _ _ h).trans (hp _ h).symm
  funext l
  by_cases h : l.length = 3
  · obtain ⟨x,y,z,rfl⟩ : ∃ x y z, l = [x,y,z] := by
      rcases l with _|⟨x,_|⟨y,_|⟨z,_|l⟩⟩⟩ <;> simp_all
    simp [dx,head,edge]; abel
  exact hp.d _ h

theorem obstruction [Group.ResiduallyFinite G] (p : G →* D) (x : G)
    (hx : x ≠ 1) (hk : p x = 1) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ ∃ z : C U ℤ, Closed 1 z ∧
      push ℤ (p.comp U.subtype) z = 0 ∧ ¬ ∃ y, bd ℤ 2 y = z := by
  obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hx
  let f := QuotientGroup.mk' N.toSubgroup
  let V := Subgroup.zpowers (f x)
  let U := V.comap f
  let g : U := ⟨x,Subgroup.mem_zpowers _⟩
  have : V.FiniteIndex := by infer_instance
  let : CommGroup V := { (inferInstance : Group V) with
    mul_comm := fun a b => Subtype.ext (by
      obtain ⟨m,hm⟩ := a.property
      obtain ⟨n,hn⟩ := b.property
      rw [Subgroup.coe_mul,Subgroup.coe_mul,← hm,← hn,← zpow_add,← zpow_add,add_comm]) }
  refine ⟨U,inferInstance,loop g,loop_closed _,loop_kernel _ hk,?_⟩
  rintro ⟨y,hy⟩
  have h := eval_bd (R:=ℤ) (edge_cycle (over f V)) y
  rw [hy,loop,map_sub,eval_at,eval_at] at h
  have hc : over f V g = 1 := by
    apply Additive.ofMul.injective
    simpa [edge] using h
  exact hN ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hc))

end Chains
end ProfiniteFibres.Ordinary
