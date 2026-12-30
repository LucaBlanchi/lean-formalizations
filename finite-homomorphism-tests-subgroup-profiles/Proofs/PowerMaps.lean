module

public import Proofs.Stabilizers

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

open Characters Tests
variable {n : ℕ} {X Y : Type} [Group X] [Group Y]

/-- Multiplication law for the semidirect product in (3).
The basis identifies reduction mod p with K. The second layer uses p times
any vector of integer representatives. -/
def Model (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (a : K) (X : Type) [Group X] :=
  ∃ q : ((Fin n → ZMod (p^2)) × ZMod p) ≃ X,
    ∀ x y : Fin n → ZMod (p^2), ∀ s t : ZMod p,
      let w := e (fun i => ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (y i))
      let u := e.symm (s • (a*w))
      q (x,s) * q (y,t) = q (x+y+(fun i => (p : ZMod (p^2)) * (u i).val),s+t)

set_option backward.isDefEq.respectTransparency false in
lemma model_iff (e : Vec p n ≃ₗ[ZMod p] K) :
    Model e a X ↔ Nonempty (G (Frame.regular e) a ≃* X) := by
  let D := Frame.regular e
  have hm (x y : G D a) : G.coords D a (x*y) =
      let w := e (fun i => Layers.red p (y.v i))
      let u := e.symm (x.t • (a*w))
      let v : D.V := fun i => (p : ZMod (p^2)) * (u i).val
      (x.v+y.v+v,x.t+y.t) := by
    refine Prod.ext (congrArg (fun z => x.v+y.v+z) ?_) rfl
    funext i
    change Layers.embed p _ = _
    rw [← Layers.embed_nat,ZMod.natCast_zmod_val]
    rfl
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨{ (G.coords D a).trans q with map_mul' := ?_ }⟩
    intro x y
    change q (G.coords D a (x*y)) = _
    rw [hm]
    exact (hq x.v y.v x.t y.t).symm
  · rintro ⟨r⟩
    refine ⟨(G.coords D a).symm.trans r.toEquiv,fun x y s t => ?_⟩
    have h := congrArg ((G.coords D a).symm.trans r.toEquiv)
      (hm (⟨x,s⟩ : G D a) ⟨y,t⟩)
    exact (map_mul r (⟨x,s⟩ : G D a) ⟨y,t⟩).symm.trans h

theorem rigid [Finite K] (hn : 2 ≤ n) (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : Model e a X) (hy : Model e b Y)
    (h : PowerTables X Y) : Nonempty (X ≃* Y) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨u⟩ := (model_iff e).mp hx
    obtain ⟨v⟩ := (model_iff e).mp hy
    have : Finite Y := Finite.of_equiv _ v.toEquiv
    have hk : p < Nat.card K := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,← e.finrank_eq,
        Module.finrank_pi,Fintype.card_fin]
      exact lt_self_pow₀ (Fact.out : p.Prime).one_lt (by omega)
    obtain ⟨r⟩ := G.table_iso ha hb hk (ClassMap.pull u v h.map.some)
    exact ⟨u.symm.trans (r.trans v)⟩

end TwoProfiles.Siblings

namespace TwoProfiles.Families
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

/-- The action in the multiplication law of Siblings.Model, in the same coordinates. -/
def cyclicAction (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (a : K)
    (d : Multiplicative (ZMod p)) (x : Fin n → ZMod (p^2)) :=
  let w := e (fun i => ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (x i))
  let u := e.symm (d.toAdd • (a*w))
  x + fun i => (p : ZMod (p^2)) * (u i).val

end TwoProfiles.Families
