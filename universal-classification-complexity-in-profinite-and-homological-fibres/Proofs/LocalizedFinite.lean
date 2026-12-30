module

public import Proofs.LocalizedLift

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

open ProfiniteFibres.Affine

include h in
lemma finite_tests (F : Type) [Group F] [Finite F] : Finite (A →* F) := by
  have := finite_probes RankFour F
  apply Finite.of_injective (fun f : A →* F => f.comp j)
  intro f g he
  let u := f.prod g
  have hs : Function.Surjective (fun x : u.range => x ^ q) := by
    rintro ⟨_,a,rfl⟩
    obtain ⟨b,hb⟩ := h.roots a
    exact ⟨u.rangeRestrict b,Subtype.ext ((map_pow u _ _).symm.trans (congrArg u hb))⟩
  have hi := (Finite.injective_iff_surjective).mpr hs
  have hi' (n : ℕ) : Function.Injective (fun x : u.range => x ^ (q ^ n)) := by
    induction n with
    | zero => simp; exact Function.injective_id
    | succ n ih =>
      intro x y he
      change x ^ (q ^ (n + 1)) = y ^ (q ^ (n + 1)) at he
      rw [pow_succ q n,pow_mul x (q ^ n) q,pow_mul y (q ^ n) q] at he
      exact ih (hi he)
  ext a
  obtain ⟨n,x,hx⟩ := h.clear a
  let v := u.comp j
  have hj : Function.Injective (fun x : v.range => x ^ (q ^ n)) := by
    intro x y e
    have le : v.range ≤ u.range := by rintro _ ⟨a,rfl⟩; exact ⟨j a,rfl⟩
    exact Subtype.ext (congrArg (fun z : u.range => z.val)
      (hi' n (a₁:=⟨_,le x.property⟩) (a₂:=⟨_,le y.property⟩)
        (Subtype.ext (congrArg (fun z : v.range => z.val) e))))
  obtain ⟨⟨_,b,rfl⟩,hb⟩ := Finite.surjective_of_injective hj (v.rangeRestrict x)
  have he' : (u.rangeRestrict a) ^ (q ^ n) = (u.rangeRestrict (j b)) ^ (q ^ n) := by
    rw [← map_pow,hx]
    exact Subtype.ext (congrArg (fun z : v.range => z.val) hb.symm)
  have e : u a = u (j b) := congrArg Subtype.val (hi' n he')
  exact (congrArg Prod.fst e).trans ((DFunLike.congr_fun he b).trans (congrArg Prod.snd e).symm)

def reduce_coord (i : Four) (n : ℕ) : RankFour →* Multiplicative (ZMod n) where
  toFun x := .ofAdd (vector x i : ZMod n)
  map_one' := by apply Multiplicative.toAdd.injective; cases i <;> simp [vector]
  map_mul' x y := by apply Multiplicative.toAdd.injective; cases i <;> simp [vector]

include h in
lemma residual [IsMulTorsionFree A] : Group.ResiduallyFinite A := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro a ha
  obtain ⟨n,x,hx⟩ := h.clear a
  have hn : x ≠ 1 := by
    intro e
    rw [e,map_one] at hx
    exact ha (pow_left_injective (power_ne n) (hx.trans (one_pow _).symm))
  have hv : ∃ i, vector x i ≠ 0 := by
    by_contra! h
    apply hn; apply column_inj
    rw [column_one]
    ext i j; exact h i
  obtain ⟨i,hi⟩ := hv
  let m := 1 + q * (vector x i).natAbs
  have hm : (vector x i).natAbs < m := by unfold m q odd; omega
  have : NeZero m := ⟨by omega⟩
  let F := Multiplicative (ZMod m)
  have hc : (Nat.card F).Coprime q := by
    rw [Nat.card_congr (Multiplicative.toAdd : F ≃ ZMod m),Nat.card_zmod]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
  let t : MulAut F := MulEquiv.ofBijective (powMonoidHom q) hc.pow_left_bijective
  obtain ⟨f,hf⟩ := lift h (reduce_coord i m) t (fun x => (map_pow _ _ _).symm)
  refine ⟨F,_,inferInstance,f,fun he => hi ?_⟩
  have e : (vector x i : ZMod m) = 0 := by
    have e := (hf a n x hx).symm
    rw [he,map_one] at e
    exact congrArg Multiplicative.toAdd e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
    (by simpa using hm)

end ProfiniteFibres.Dilation
