module

public import Matrices.LocalOrderType

@[expose] public section

/-! Counting stable kernels by the images of the generators and the descended operator. -/
namespace Matrices.LocalOrder
noncomputable section

variable {a : ℕ} {S M : Type} [AddCommGroup S] [AddCommGroup M]

def Generates (u : S →+ S) (v : Fin a → S) : Prop :=
  ∀ H : AddSubgroup S, H ≤ H.comap u → (∀ i,v i ∈ H) → H = ⊤

theorem Generates.hom_ext {u : S →+ S} {v : Fin a → S} (hv : Generates u v)
    {f g : S →+ M} (h : ∀ i,f (v i) = g (v i))
    {t : M →+ M} (hf : ∀ x,f (u x) = t (f x)) (hg : ∀ x,g (u x) = t (g x)) : f = g := by
  let L : AddSubgroup S := {
    carrier := {x | f x = g x}
    zero_mem' := by simp
    add_mem' := by rintro x y (hx : f x = g x) (hy : f y = g y); simp [hx,hy]
    neg_mem' := by rintro x (hx : f x = g x); simp [hx] }
  have he : L = ⊤ := hv L (by
    intro x hx
    change f (u x) = g (u x)
    rw [hf,hg,show f x = g x from hx]) h
  exact DFunLike.ext _ _ fun x => show x ∈ L from he.symm ▸ AddSubgroup.mem_top x

private def descend {H : AddSubgroup S} (u : S →+ S) (hu : H ≤ H.comap u)
    (e : S ⧸ H ≃+ M) : M →+ M :=
  e.toAddMonoidHom.comp ((QuotientAddGroup.map H H u hu).comp e.symm.toAddMonoidHom)

private def present {H : AddSubgroup S} (e : S ⧸ H ≃+ M) : S →+ M :=
  e.toAddMonoidHom.comp (QuotientAddGroup.mk' H)

private theorem present_ker {H : AddSubgroup S} (e : S ⧸ H ≃+ M) : (present e).ker = H := by
  ext x
  change e (x : S ⧸ H) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective,QuotientAddGroup.eq_zero_iff]

private theorem present_comm {H : AddSubgroup S} (u : S →+ S) (hu : H ≤ H.comap u)
    (e : S ⧸ H ≃+ M) (x : S) :
    present e (u x) = descend u hu e (present e x) := by
  change e (↑(u x) : S ⧸ H) =
    e (QuotientAddGroup.map H H u hu (e.symm (e (x : S ⧸ H))))
  rw [AddEquiv.symm_apply_apply,QuotientAddGroup.map_mk]

theorem fixed_type_count [Finite M] {u : S →+ S} {v : Fin a → S} (hv : Generates u v)
    (s : Finset (AddSubgroup S)) (hs : ∀ H ∈ s,H ≤ H.comap u)
    (he : ∀ H ∈ s,Nonempty (S ⧸ H ≃+ M)) {c : ℕ} (hm : AutBound M c) :
    s.card ≤ c * Nat.card M ^ a := by
  classical
  let e (H : s) := (he H H.property).some
  let E (x : s × (M ≃+ M)) := (e x.1).trans x.2
  let code : s × (M ≃+ M) → (M →+ M) × (Fin a → M) := fun x =>
    (descend u (hs x.1 x.1.property) (E x),fun i => present (E x) (v i))
  have hi : Function.Injective code := by
    rintro ⟨H,b⟩ ⟨J,d⟩ hc
    have hu := congrArg Prod.fst hc
    have ht := congrArg Prod.snd hc
    change descend u _ ((e H).trans b) = descend u _ ((e J).trans d) at hu
    have hf : present ((e H).trans b) = present ((e J).trans d) :=
      hv.hom_ext (fun i => congrFun ht i) (present_comm u (hs H H.property) _) (by
        intro x; rw [hu]; exact present_comm u (hs J J.property) _ x)
    have h : H = J := by
      apply Subtype.ext
      simpa only [present_ker] using congrArg AddMonoidHom.ker hf
    subst J
    have hb : b = d := by
      ext z
      obtain ⟨y,rfl⟩ := (e H).surjective z
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H.val y
      exact DFunLike.congr_fun hf x
    subst d
    rfl
  let := finite_hom M M
  have hc := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := ↥s),
    Fintype.card_coe] at hc
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := M ≃+ M))
  exact hc.trans ((Nat.mul_le_mul_right _ hm).trans_eq (mul_right_comm _ _ _))

end
end Matrices.LocalOrder
