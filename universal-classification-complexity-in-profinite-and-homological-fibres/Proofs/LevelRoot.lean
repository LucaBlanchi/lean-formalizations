module

public import Proofs.Level
public import Proofs.Rung
public import Proofs.Series

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

lemma Level.rooting [IsMulTorsionFree A] (hp : Level U p m) (hs : Level U s n)
    (hu : Refines p s u) (hU : fibreMod α m ≤ U) (hk : k ≠ 0) (hn : m*k ∣ n) :
    Nonempty (Rooting p s u k) := by
  have he (x : s.ker) : ∃ a : p.ker, hp.embed a ^ k = hs.embed x := by
    obtain ⟨b,hb⟩ := power_le hn (hs.on_fibre x).2
    let a : Ext α := inl (b^m)
    have ha : a ∈ fibreMod α m := ⟨_,⟨b,rfl⟩,rfl⟩
    refine ⟨⟨⟨a,hU ha⟩,(hp.2 _).mpr ha⟩,?_⟩
    change (b^m)^k = _
    rw [← pow_mul]; exact hb
  choose r hr using he
  have hi (x y : p.ker) (h : hp.embed x ^ k = hp.embed y ^ k) : x = y :=
    hp.inj (pow_left_injective hk h)
  let f : s.ker →* p.ker := {
    toFun := r
    map_one' := hi _ _ (by rw [hr,map_one,map_one,one_pow])
    map_mul' := fun x y => hi _ _ (by rw [hr,map_mul,map_mul,mul_pow,hr,hr]) }
  refine ⟨hu,f,fun x => hp.inj ?_,fun {x y} h => hi x y ?_⟩
  · rw [map_pow,show f x = r x from rfl,hr]; rfl
  rw [← map_pow,← map_pow]; exact congrArg hp.embed h

lemma Level.scalar_at (hp : Level U p m) {w : B} (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hk : (inr w : Ext α)^k ∈ U)
    (hn : ∀ a : A, a^(2^k) * a⁻¹ ∈ powers A m) :
    let z : U := ⟨inr w ^ k,hk⟩
    (∀ a, Commute (p z) a) ∧ ∀ x : p.ker, z*x.val = (x^(2^k)).val*z := by
  let z : U := ⟨inr w ^ k,hk⟩
  have hz : z.val.right = w^k := by
    change rightHom (inr w ^ k : Ext α) = _
    rw [map_pow,rightHom_inr]
  have hx : z.val.left = 1 := by
    change (inr w ^ k : Ext α).left = 1
    rw [← map_pow]; rfl
  refine ⟨?_,?_⟩
  · intro a; obtain ⟨g,rfl⟩ := hp.1 a
    change p z * p g = p g * p z
    rw [← map_mul,← map_mul,← mul_inv_eq_one,← map_inv,← map_mul,hp.2]
    have he : z.val * g.val * (g.val*z.val)⁻¹ =
        inl (g.val.left^(2^k)*g.val.left⁻¹) := by
      rw [mul_inv_eq_iff_eq_mul]
      apply SemidirectProduct.ext
      · simp [hx,hz,map_pow,pow_apply ha,mul_assoc]; rw [← map_pow,left_inl]
      simp [hz,((hw _).pow_left k).eq]; rw [← map_pow,right_inl]
    exact ⟨_,hn _,he.symm⟩
  intro x; apply Subtype.ext
  change z.val * x.val.val = x.val.val^(2^k) * z.val
  rw [fibre_identity (hp.on_fibre x).1,← mul_inv_eq_iff_eq_mul,conjugate_inl,hz,
    map_pow,pow_apply ha,map_pow]

lemma Level.scalar (hp : Level U p m) {w : B} (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hk : (inr w : Ext α)^k ∈ U)
    (hn : ∀ a : A, a^(2^k) * a⁻¹ ∈ powers A m) :
    ∃ z : U, (∀ a, Commute (p z) a) ∧ ∀ x : p.ker, z*x.val = (x^(2^k)).val*z :=
  ⟨_,hp.scalar_at hw ha hk hn⟩

end ProfiniteFibres.Ordinary
