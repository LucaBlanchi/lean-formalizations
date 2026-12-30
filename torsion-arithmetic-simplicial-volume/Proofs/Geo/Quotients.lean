module

public import Proofs.Geo.Complete

/-! Free and p-primary summands supply all residues and all classes killed by p. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {B r : ℕ} {t : Fin r → ℕ}

lemma Full.quotient (g : Full p X d B t) :
    ∃ x : ((Fin B → Fin p) × (Fin r → Fin p)) → Cohomology ℤ X d,
      ∀ a, ∃ i w, a = x i + (p:ℤ) • w := by
  obtain ⟨_,i,j,q,h,_⟩ := g
  let f (z : (Fin B → Fin p) × (Fin r → Fin p)) : Parts p B t :=
    (fun x => (z.1 x).val,fun x => (z.2 x).val)
  refine ⟨fun z => i (f z),fun a => ?_⟩
  choose x u e using fun n => digit_rem p ((j a).1 n)
  choose y v w using fun n => digit_quotient ((j a).2 n)
  have r : j a = f (x,y) + (p:ℤ) • ((u,v) : Parts p B t) :=
    Prod.ext (funext e) (funext w)
  obtain ⟨b,hb⟩ := h (a - i (j a)) (by rw [map_sub,q _,sub_self])
  refine ⟨(x,y),b + i (u,v),?_⟩
  rw [smul_add,hb,r,map_add,map_smul]
  abel

lemma Full.killed (g : Full p X d B t) :
    ∃ y : (Fin r → Fin p) → Cohomology ℤ X d,
      (∀ a, (p:ℤ) • a = 0 → ∃ j, a = y j) ∧ ∀ j, (p:ℤ) • y j = 0 := by
  obtain ⟨e,i,j,q,_,h⟩ := g
  let f (z : Fin r → Fin p) : Parts p B t :=
    (0,fun x => (p:Mod p (t x))^(t x-1) * (z x).val)
  refine ⟨fun z => i (f z),?_,?_⟩
  · intro a ha
    have r : (p:ℤ) • j a = 0 := by rw [←map_smul,ha,map_zero]
    have w : (j a).1 = 0 := by
      funext n
      have u : (p:ℤ) * (j a).1 n = 0 := congrArg (fun z : Parts p B t => z.1 n) r
      exact (mul_eq_zero.mp u).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne _))
    choose z b using fun n => digit_killed (e n) ((j a).2 n)
      (congrArg (fun z : Parts p B t => z.2 n) r)
    have v : j a = f z := Prod.ext w (funext b)
    refine ⟨z,?_⟩
    change a = i (f z)
    rw [←v,←sub_eq_zero]
    apply h
    · rw [map_sub,q _,sub_self]
    rw [smul_sub,←map_smul,r,map_zero,ha,sub_zero]
  intro z
  rw [←map_smul]
  refine Eq.trans (congrArg i ?_) (map_zero i)
  apply Prod.ext
  · exact smul_zero (M:=Fin B → ℤ) (p:ℤ)
  funext n
  change (p:ℤ) • ((p:Mod p (t n))^(t n-1) * (z n).val) = 0
  rw [zsmul_eq_mul,Int.cast_natCast,←mul_assoc,←pow_succ',
    Nat.sub_add_cancel (e n),←Nat.cast_pow,ZMod.natCast_self,zero_mul]

end Profile

end CapVolume
