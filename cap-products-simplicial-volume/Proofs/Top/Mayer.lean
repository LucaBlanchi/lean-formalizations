module

public import Proofs.Top.Split

/-! The top-degree part of Mayer–Vietoris, including the kernel condition in the overlap. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

variable {d : ℕ}

structure TopBound (U : Set X) (d : ℕ) : Prop where
  thin : Thin U d
  high : ∀ m > d, High U m

lemma Contraction.top (h : Contraction U) : TopBound U 0 := by
  refine ⟨h.thin,?_⟩
  rintro (_|m) p
  · omega
  exact h.high

structure KernelBound (U V : Set X) (d : ℕ) : Prop where
  thin : ∀ z y : Sc X d, Inside (U ∩ V) z → Inside (U ∩ V) y →
    Cycle z → Cycle y → Fills U z → Fills U y →
      Fills (U ∩ V) z ∨ Fills (U ∩ V) y ∨ Fills (U ∩ V) (z+y)
  high : ∀ m > d, ∀ z : Sc X m, Inside (U ∩ V) z → Cycle z → Fills U z → Fills (U ∩ V) z

lemma ordinary (h : TopBound (U ∩ V) d) : KernelBound U V d :=
  ⟨fun z y a b r s _ _ => h.thin z y a b r s,fun m t z a r _ => h.high m t z a r⟩

lemma cover_top (p : Cover U V) (a : ∀ m > d, High U m) (b : ∀ m > d, High V m)
    (h : KernelBound U V d) : TopBound (U ∪ V) (d+1) := by
  constructor
  · intro c f t u g l
    obtain ⟨z,r⟩ := p.cut t g
    obtain ⟨y,s⟩ := p.cut u l
    have hu := a _ (Nat.lt_succ_self d)
    have hv := b _ (Nat.lt_succ_self d)
    exact (h.thin z y r.inside s.inside r.cycle s.cycle r.bounds s.bounds).imp
      (r.fill hu hv) (Or.imp (s.fill hu hv) ((r.add s).fill hu hv))
  rintro (_|m) t
  · omega
  intro c u g
  obtain ⟨z,r⟩ := p.cut u g
  exact r.fill (a _ (by omega)) (b _ (by omega)) (h.high m (by omega) z r.inside r.cycle r.bounds)

lemma cover_top_of_top {j k : ℕ} (p : Cover U V)
    (a : TopBound U j) (b : TopBound V k) (s : j ≤ d) (t : k ≤ d)
    (h : TopBound (U ∩ V) d) : TopBound (U ∪ V) (d+1) :=
  cover_top p (fun m r => a.high m (s.trans_lt r)) (fun m r => b.high m (t.trans_lt r)) (ordinary h)

end CapVolume.Top
