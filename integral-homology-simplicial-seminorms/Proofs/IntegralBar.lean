module

public import Proofs.Charts
public import Proofs.Bar

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter
noncomputable section

/-- Finite homogeneous chains in coinvariant coordinates. -/
abbrev Chains (R E : Type) [Zero R] (n : ℕ) := (Fin n → E) →₀ R

variable {E K R : Type} [Group E] [Group K] [CommRing R] {j : E →* K} {n b : ℕ}

def simplex (R : Type) [CommRing R] (x : Fin (n+1) → E) : Chains R E n :=
  Finsupp.single (Bar.normTuple x) 1

def lower (E R : Type) [Group E] [CommRing R] (n : ℕ) : Chains R E (n+1) →ₗ[R] Chains R E n :=
  Finsupp.linearCombination R (fun x : Fin (n+1) → E =>
    ∑ i : Fin (n+2), (-1:R)^i.val • simplex R (Bar.unitTuple x ∘ i.succAbove))

def pushed (R : Type) [CommRing R] (j : E →* K) (n : ℕ) : Chains R E n →ₗ[R] Chains R K n :=
  Finsupp.linearCombination R (fun x : Fin n → E => Finsupp.single (j ∘ x) (1:R))

def homology_injective (j : E →* K) (R : Type) [CommRing R] (n : ℕ) :=
  ∀ x : Chains R E n, (∃ y, lower K R n y = pushed R j n x) → ∃ z, lower E R n z = x

theorem simplex_unit (x : Fin n → E) : simplex R (Bar.unitTuple x) = Finsupp.single x 1 := by
  have he : Bar.normTuple (Bar.unitTuple x) = x := by ext; simp [Bar.normTuple,Bar.unitTuple]
  rw [simplex,he]

theorem simplex_inv (a : E) (x : Fin (n+1) → E) : simplex R (fun i => a*x i) = simplex R x := by
  unfold simplex
  congr 1
  funext k
  simp [Bar.normTuple,mul_assoc]

theorem normTuple_eq (x : Fin (n+1) → E) :
    Bar.unitTuple (Bar.normTuple x) = fun i => (x 0)⁻¹*x i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Bar.unitTuple]
  · simp [Bar.unitTuple,Bar.normTuple]

theorem lower_simplex (x : Fin (n+2) → E) :
    lower E R n (simplex R x) = ∑ i : Fin (n+2), (-1:R)^i.val • simplex R (x ∘ i.succAbove) := by
  rw [lower,simplex,Finsupp.linearCombination_single,one_smul,normTuple_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg ((-1:R)^i.val • ·)
    (simplex_inv _ (x ∘ i.succAbove))

theorem pushed_simplex (x : Fin (n+1) → E) :
    pushed R j n (simplex R x) = simplex R (j ∘ x) := by
  rw [pushed,simplex,Finsupp.linearCombination_single,one_smul,simplex]
  congr 1
  funext k
  simp [Bar.normTuple]

theorem on_simplex {M : Type*} [AddCommGroup M] [Module R M] (f g : Chains R E n →ₗ[R] M)
    (h : ∀ t, f (simplex R t) = g (simplex R t)) : f = g := by
  apply Finsupp.lhom_ext
  intro x c
  have he := h (Bar.unitTuple x)
  rw [simplex_unit] at he
  rw [show Finsupp.single x c = c • Finsupp.single x (1:R) by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,he]

theorem pushed_lower (x : Chains R E (n+1)) :
    pushed R j n (lower E R n x) = lower K R n (pushed R j (n+1) x) := by
  have h : (pushed R j n).comp (lower E R n) = (lower K R n).comp (pushed R j (n+1)) := by
    apply on_simplex
    intro t
    simp only [LinearMap.comp_apply,lower_simplex,pushed_simplex,map_sum,map_smul]
    rfl
  exact LinearMap.congr_fun h x

theorem eventually_on_simplex {M : Type*} [AddCommGroup M] [Module R M]
    (f g : ℕ → Chains R E n →ₗ[R] M)
    (h : ∀ t, ∀ᶠ m in atTop, f m (simplex R t) = g m (simplex R t)) (x) :
    ∀ᶠ m in atTop, f m x = g m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    filter_upwards [hx,hy] with m he hf
    rw [map_add,map_add,he,hf]
  | single x c =>
    filter_upwards [h (Bar.unitTuple x)] with m he
    rw [simplex_unit] at he
    rw [show Finsupp.single x c = c • Finsupp.single x (1:R) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,he]

namespace Charts
variable (p : Charts j b)

def total (R : Type) [CommRing R] (m : ℕ) (x : Fin (n+1) → K) : Chains R E n :=
  ∑ l, simplex R (p.coord m l ∘ x)

def transfer (R : Type) [CommRing R] (n m : ℕ) : Chains R K n →ₗ[R] Chains R E n :=
  Finsupp.linearCombination R (fun x => p.total R m (Bar.unitTuple x))

theorem total_inv (a : K) (x : Fin (n+1) → K) :
    ∀ᶠ m in atTop, p.total R m (fun i => a*x i) = p.total R m x := by
  filter_upwards [eventually_all.mpr (fun i => p.shift a (x i))] with m h
  apply Fintype.sum_equiv (p.twist m a)
  intro l
  have he : p.coord m l ∘ (fun i => a*x i) =
      fun i => p.coord m l a * (p.coord m (p.twist m a l) ∘ x) i :=
    funext (fun i => h i l)
  rw [he,simplex_inv]

theorem transfer_simplex (x : Fin (n+1) → K) :
    ∀ᶠ m in atTop, p.transfer R n m (simplex R x) = p.total R m x := by
  simp only [transfer,simplex,Finsupp.linearCombination_single,one_smul,normTuple_eq]
  exact p.total_inv _ _

theorem transfer_id (x : Chains R E n) :
    ∀ᶠ m in atTop, p.transfer R n m (pushed R j n x) = ((b^m:ℕ):R) • x := by
  refine eventually_on_simplex (fun m => (p.transfer R n m).comp (pushed R j n))
    (fun m => ((b^m:ℕ):R) • LinearMap.id) ?_ x
  intro t
  filter_upwards [eventually_all.mpr (fun i => p.diag (t i)),
    p.transfer_simplex (R:=R) (j ∘ t)] with m h he
  rw [LinearMap.comp_apply,pushed_simplex,he]
  have h' (l) : p.coord m l ∘ (j ∘ t) = t := funext (fun i => h i l)
  simp only [total,h',Finset.sum_const,Finset.card_univ,Fintype.card_fin,LinearMap.smul_apply,LinearMap.id_apply,Nat.cast_smul_eq_nsmul]

theorem transfer_bd (x : Chains R K (n+1)) :
    ∀ᶠ m in atTop, p.transfer R n m (lower K R n x) = lower E R n (p.transfer R (n+1) m x) := by
  refine eventually_on_simplex (fun m => (p.transfer R n m).comp (lower K R n))
    (fun m => (lower E R n).comp (p.transfer R (n+1) m)) ?_ x
  intro t
  filter_upwards [p.transfer_simplex (R:=R) t,
    eventually_all.mpr (fun i : Fin (n+2) => p.transfer_simplex (R:=R) (t ∘ i.succAbove))] with m h he
  simp only [LinearMap.comp_apply,lower_simplex,h,map_sum,map_smul,he,total,Finset.smul_sum]
  rw [Finset.sum_comm]
  rfl

include p in
theorem power_boundary {x : Chains R E n} (hx : ∃ y, lower K R n y = pushed R j n x) :
    ∀ᶠ m in atTop, ∃ z, lower E R n z = ((b^m:ℕ):R) • x := by
  obtain ⟨y,hy⟩ := hx
  filter_upwards [p.transfer_id x,p.transfer_bd y] with m h he
  exact ⟨_,he.symm.trans (by rw [hy,h])⟩

end Charts

theorem coprime_injection (p : Charts j 11) (q : Charts j 13) :
    homology_injective j R n := by
  intro x hx
  obtain ⟨m,⟨y,hy⟩,⟨z,hz⟩⟩ := ((p.power_boundary hx).and (q.power_boundary hx)).exists
  obtain ⟨a,b,he⟩ := ((show Nat.Coprime 11 13 by decide).pow m m).isCoprime
  refine ⟨(a:R) • y + (b:R) • z,?_⟩
  rw [map_add,map_smul,map_smul,hy,hz,smul_smul,smul_smul,← add_smul]
  have hh : (a:R) * ((11^m:ℕ):R) + (b:R) * ((13^m:ℕ):R) = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] using congrArg (Int.cast : ℤ → R) he
  rw [hh,one_smul]

end
end ZeroSeminorm.Digits
