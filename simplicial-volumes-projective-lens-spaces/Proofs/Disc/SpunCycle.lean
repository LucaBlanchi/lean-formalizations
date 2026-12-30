module

public import Proofs.Disc.Prisms

/-! A closed family with exactly the same projection at every exponent. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

lemma tri_shift (a x y z : ZMod p) (i j k : Fin 2) :
    triSlab (A:=A) s (a+x,i) (a+y,j) (a+z,k) = triSlab s (x,i) (y,j) (z,k) := by
  let v : Fin 3 → Site p := ![(x,i),(y,j),(z,k)]
  let w : Fin 3 → Site p := ![(a+x,i),(a+y,j),(a+z,k)]
  have e : Prod.fst ∘ w = fun l => a + (Prod.fst ∘ v) l := by
    funext l;fin_cases l <;> rfl
  have f : Prod.snd ∘ w = Prod.snd ∘ v := by funext l;fin_cases l <;> rfl
  change slab (A:=A) s (by decide : 3 ≤ 4) w = slab _ _ v
  unfold slab
  rw [e,f,spun_shift]

lemma band_shift (x : ZMod p) : band (A:=A) s 1 (1+x) = band s 0 x := by
  have e : band (A:=A) s (1+(0:ZMod p)) (1+x) = band s 0 x := by
    unfold band
    rw [tri_shift,tri_shift]
  simpa only [add_zero] using e

def spunCycle (p s : ℕ) [Fact p.Prime] [NeZero s] :
    Sc (ZMod p) (Odd (p*s) 1) 4 :=
  ∑ i : ZMod p, hopfPrism s 0 1 (1+i)

lemma spun_closed (p s : ℕ) [Fact p.Prime] [NeZero s] : Cycle (spunCycle p s) := by
  have t : ∑ i : ZMod p, band (A:=ZMod p) s 0 i = ∑ i : ZMod p, band s 0 (1+i) :=
    (Fintype.sum_equiv (Equiv.addLeft (1:ZMod p)) _ _ (by intro i;rfl)).symm
  change bd _ = 0
  simp only [spunCycle,map_sum,bd_hopfPrism,band_shift,sum_add_distrib,sum_sub_distrib,t,
    sub_self,zero_add,sum_const,card_univ,ZMod.card,←Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_self,zero_smul]

lemma spun_same (p s : ℕ) [Fact p.Prime] [NeZero s] :
    push (projectBase _) (spunCycle p s) = push (projectBase _) (spunCycle p 1) := by
  simp only [spunCycle,map_sum,hopfPrism,map_add,map_sub,tetSlab,slab,push_cell,spun_base]

lemma fixed_fill (p : ℕ) [Fact p.Prime] :
    ∃ c : Sc (ZMod p) (Sphere 3) 5, ∀ s : ℕ, ∀ [NeZero s],
      bd c = push (projectBase _) (spunCycle p s) := by
  obtain ⟨z,_,e⟩ := sphere2_high (ZMod p) (by decide : 4 ≠ 3) _ (inside_univ _)
    ((spun_closed p 1).push (projectBase _))
  exact ⟨z,fun s _ => e.trans (spun_same p s).symm⟩

end CyclicBar.Geo
