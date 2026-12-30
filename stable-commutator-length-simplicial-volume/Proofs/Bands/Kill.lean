module
public import Proofs.Bands.Anchor

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

def Kill (G : Type) [Group G] (s : List G) :=
  ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧
  ∃ i : G →* H, Injective i ∧
    (∀ (K : Type) [CommGroup K] (p : H →* K), p.comp i = 1 → p = 1) ∧
    (∀ (K : Type) [CommGroup K] (p : H →* K), ∀ g ∈ s, p (i g) = 1) ∧
    ∀ d : ℝ, 0 ≤ d → ∀ q : Dual G, QM d q → (∀ g ∈ s, q (atom g) = 0) →
      ∃ v : Dual H, QM d v ∧ v.comp (push i) = q

lemma one_kill [Group.IsFinitelyPresented G] (g : G) : Kill G [g] := by
  obtain ⟨A,ga,pa,fa,t,ht⟩ := anchor
  let l := zpowersHom (Coprod G A) (Coprod.inl g * Coprod.inr t)
  let r := zpowersHom A t
  let b : G →* Coprod G A := Coprod.inl
  let a : A →* Coprod G A := Coprod.inr
  let f : Coprod G A →* G := Coprod.lift (MonoidHom.id _) 1
  let h : Coprod G A →* A := Coprod.lift 1 (MonoidHom.id _)
  have he : h.comp l = r := by
    apply MonoidHom.ext_mint
    change h ((Coprod.inl g * Coprod.inr t) ^ (1:ℤ)) = t ^ (1:ℤ)
    simp [h]
  have hl : Injective l := by
    intro x y e
    apply ht
    change r x = r y
    rw [← he,MonoidHom.comp_apply,MonoidHom.comp_apply,e]
  let i := (first l r).comp b
  refine ⟨_,inferInstance,fp_attach l r,i,(first_injective l r hl ht).comp ?_,?_,?_,?_⟩
  · exact LeftInverse.injective (f:=b) (g:=f) (fun _ => rfl)
  · intro K _ p hp
    apply PushoutI.hom_ext_nonempty
    rintro (_|_)
    · change p.comp (first l r) = 1
      apply Coprod.hom_ext
      · exact hp
      · exact MonoidHom.ext (fun x => from_perfect ((p.comp (first l r)).comp a) x)
    · exact MonoidHom.ext (fun x => from_perfect (p.comp (second l r)) x)
  · intro K _ p x hx
    obtain rfl := List.mem_singleton.mp hx
    have e := congrArg p (amalgam_edge l r (Multiplicative.ofAdd 1))
    change p (first l r ((b x * a t) ^ (1:ℤ))) = p (second l r (t ^ (1:ℤ))) at e
    have eu : p (second l r t) = 1 := from_perfect (p.comp (second l r)) _
    have ev : p (first l r (a t)) = 1 := from_perfect ((p.comp (first l r)).comp a) _
    simpa [i,ev,eu] using e
  intro d hd q hq h0
  have eg : f (Coprod.inl g * Coprod.inr t) = g := by simp [f]
  have eq : (q.comp (push f)).comp (push l) = (0 : Dual A).comp (push r) := by
    apply dual_ext
    intro n
    simp only [LinearMap.comp_apply,push_atom]
    change q (atom (f ((Coprod.inl g * Coprod.inr t) ^ n.toAdd))) = 0
    rw [map_zpow,eg,hq.power,h0 g (by simp),mul_zero]
  obtain ⟨v,hv,eh,_⟩ := exact_gluing hl ht d hd _ _ (hq.pull f) (QM.zero hd) eq
  refine ⟨v,hv,?_⟩
  unfold i
  rw [push_comp,← LinearMap.comp_assoc,eh]
  apply dual_ext
  intro x
  simp [b,f]

end DiagonalAmalgam.Bands
