module

public import Proofs.Refine

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid Multiplicative

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
variable {p n : ℕ} [hp : Fact p.Prime]

def coordinate (p n : ℕ) (φ : ∀ i, Height (B i)) :
    CoprodI B →* ι → Multiplicative (ZMod (p^n)) :=
  CoprodI.lift fun i =>
   { toFun := fun g j => ofAdd (if j = i then ((ht (φ i) g : ℤ) : ZMod (p^n)) else 0)
     map_one' := by
       ext j; simp [ht]
     map_mul' := by
       intro g h
       ext j; by_cases e : j = i <;> simp [e] }

lemma coordinate_eq (p n : ℕ) (φ : ∀ i, Height (B i)) {i : ι} (g : B i) (j : ι) :
    toAdd (coordinate p n φ (CoprodI.of g) j) =
       if j = i then ((ht (φ i) g : ℤ) : ZMod (p^n)) else 0 := by
  rw [coordinate, CoprodI.lift_of]; rfl

lemma coordinate_kernel [Finite ι] (p n : ℕ) [Fact p.Prime] (φ : ∀ i, Height (B i)) :
    Basic p (coordinate p n φ).ker := by
  apply Basic.ker
  intro g
  refine ⟨n, Subtype.ext ?_⟩
  change g.val^(p^n) = 1
  funext j
  apply toAdd.injective
  simp [toAdd_pow,nsmul_eq_mul]

lemma orbit_card {D Q : Type} [Group D] [Group Q] (ρ : D →* Q) :
    Nat.card (Orbits (base ρ)) ∣ Nat.card Q := by
  let f : Orbits (base ρ) × ρ.range → Q := fun u => u.2.val * u.1.out
  have he (u : Orbits (base ρ)) (r : ρ.range) : cls (base ρ) (r.val*u.out) = u := by
    obtain ⟨_,g,rfl⟩ := r
    exact (cls_move (base ρ) g u.out).trans (cls_out u)
  have hi : Function.Injective f := by
    rintro ⟨u,r⟩ ⟨v,t⟩ (h : r.val*u.out = t.val*v.out)
    have huv := (he u r).symm.trans ((congrArg (cls (base ρ)) h).trans (he v t))
    subst v
    rw [show r = t from Subtype.ext (mul_right_cancel h)]
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := (same_iff _ _ _).mp (cls_out (cls (base ρ) x))
    exact ⟨(cls (base ρ) x, ρ.rangeRestrict g),hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_prod]
  exact dvd_mul_right _ _

variable {N : Subgroup (CoprodI B)} [N.Normal]

lemma count_power (hn : Basic p N) (i : ι) : ∃ k : ℕ, count N i = p^k := by
  obtain ⟨m,hm⟩ := hn.2
  have h : count N i ∣ N.index := by
    rw [counting]; exact orbit_card _
  rw [hm] at h
  obtain ⟨k,-,hk⟩ := (Nat.dvd_prime_pow hp.out).mp h
  exact ⟨k,hk⟩

lemma high {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (hn : Basic p N) (hc : N ≤ (coordinate p n φ).ker) (i : ι) :
    n ≤ level p (φ i) (factor N i) := by
  obtain ⟨b,hb,hb'⟩ := (exact_level (hφ i) (factor N i) hn.quotient).attains
  have hb₀ : CoprodI.of b ∈ N := (QuotientGroup.eq_one_iff _).mp hb
  have : toAdd (coordinate p n φ (CoprodI.of b) i) = 0 := by
    rw [MonoidHom.mem_ker.mp (hc hb₀)]; rfl
  rw [coordinate_eq,ite_eq_left rfl,hb',ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow] at this
  exact pow_index this

lemma many [Nontrivial ι] {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    (hn : Basic p N) (hc : N ≤ (coordinate p n φ).ker) (i : ι) :
    p^n ∣ count N i := by
  obtain ⟨j,hj⟩ := exists_ne i
  have := hn.finiteIndex
  let T := QuotientGroup.lift N (coordinate p n φ) hc
  let f : Orbits (base (factor N i)) → ZMod (p^n) :=
    Quotient.lift (fun x => toAdd (T x j)) (by
      rintro x _ ⟨g,rfl⟩
      have h : toAdd (T (factor N i g) j) = 0 :=
        (coordinate_eq p n φ g j).trans (ite_eq_right hj)
      simp [h])
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨b,hb⟩ := hφ j (ofAdd (z.val : ℤ))
    refine ⟨cls _ (factor N j b), ?_⟩
    change toAdd (coordinate p n φ (CoprodI.of b) j) = z
    simp [coordinate_eq,ht,hb]
  have h : p^n ≤ count N i := by
    rw [counting,← Nat.card_zmod (p^n)]
    exact Nat.card_le_card_of_surjective f hs
  obtain ⟨k,hk⟩ := count_power hn i
  rw [hk] at h ⊢
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ hp.out.one_lt).mp h)

end NonNormalTower
