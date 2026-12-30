module

public import Proofs.CubeDetect
public import Proofs.Comparison
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
def Detected {G D : Type} [Group G] [Group D] (p : G →* D) (n k : ℕ) :=
  ∃ z, Order n k z ∧ push ℤ p z = 0

def CyclicTorsion {G D : Type} [Group G] [Group D] (p : G →* D) :=
  ∀ l : ℕ, l.Prime → l.Coprime 210 → ∀ k : ℕ, k ≠ 0 →
    ∃ χ : D →* (ZMod (l^k))ˣ, χ.ker.FiniteIndex ∧ IsCyclic (D ⧸ χ.ker) ∧
      (χ.ker.comap p).FiniteIndex ∧ Detected (over p χ.ker) 4 (l^k)
open ProfiniteFibres.Dilation ProfiniteFibres.Affine
variable {A : Type} [CommGroup A] {j : RankFour →* A} {m : ℕ}

open SemidirectProduct
variable {B D : Type} [Group B] [Group D] {α : B →* MulAut A}
  {U : Subgroup (Ext α)} {p : U →* D}

def Multiplier (u : MulAut A) (f : Alt A (ZMod m)) (r : ZMod m) :=
  ∀ a b, f.B (u a) (u b) = r * f.B a b

lemma volume_inv (f g : Alt A (ZMod m))
    (h : ∀ x : U, ∃ r : ZMod m, r^2 = 1 ∧ Multiplier (α x.val.right) f r ∧
      Multiplier (α x.val.right) g r) :
    Cycle 4 (res (fun x : U => x.val.left) (four f g)) := by
  refine ⟨(four_pure f g).res _,?_,?_⟩
  · intro x
    obtain ⟨r,hr,hf,hg⟩ := h x
    funext l
    by_cases hh : l.length = 5
    · obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, l = [a,b,c,d,e] := by
        rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|l⟩⟩⟩⟩⟩ <;> simp_all
      unfold Multiplier at hf hg
      simp only [pre,res_apply,List.map_cons,List.map_nil,four,Subgroup.coe_mul,mul_left,
        tri,mul_div_mul_left_eq_div,← map_div,hf,hg]
      rw [mul_mul_mul_comm,← pow_two,hr,one_mul]
    exact (((four_pure f g).res _).res _ _ hh).trans (((four_pure f g).res _ _ hh).symm)
  change Ordinary.d _ = _
  rw [← res_d,four_cycle,map_zero]

lemma volume_torsion {k : ℕ} (hm : m.Coprime 4) (hk : 1 < k)
    (i : A →* U) (hi : ∀ a, (i a).val.left = a) (x : U) (hx : ∀ a, x*i a = i (a^k)*x)
    (hp : ∀ a, p (i a) = 1) (ha : Power A (AddCircle (1:ℚ)) 4)
    (f g : Alt A (ZMod m)) (h : ∀ y : U, ∃ r : ZMod m, r^2 = 1 ∧
      Multiplier (α y.val.right) f r ∧ Multiplier (α y.val.right) g r)
    (he : ∃ a b c e : A, (∀ x, f.B e x = 0) ∧ (∀ x, f.B c x = 0) ∧
      f.B a b = 1 ∧ g.B c e = 1) : Detected p 4 m := by
  obtain ⟨a,b,c,e,hd,hc,hf,hg⟩ := he
  obtain ⟨r,hr⟩ := cube_order hm hk i x hx ha a b c e _ (volume_inv f g h) (by
    rw [res_res,show (fun x : U => x.val.left) ∘ i = id from funext hi,res_id]
    exact pair_box f g a b c e hd hc hf hg)
  refine ⟨_,hr,?_⟩
  rw [map_nsmul,show push ℤ p (push ℤ i (cube a b c e)) = push ℤ (p.comp i) (cube a b c e) from ?_,
    cube_vanish _ hp,smul_zero]
  have h' : (push ℤ p).comp (push ℤ i) = push ℤ (p.comp i) := by
    apply ext; intro l; rw [LinearMap.comp_apply,push_at,push_at,push_at,List.map_map]; rfl
  exact DFunLike.congr_fun h' _

end Chains
end ProfiniteFibres.Ordinary
