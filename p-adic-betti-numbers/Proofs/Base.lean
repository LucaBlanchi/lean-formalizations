module

public import Proofs.Realize

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K E : Type} [Field K] [Field E]

def transport (L : K →+ E) : Grid p M K →+ Grid p M E where
  toFun f x y := L (f x y)
  map_zero' := by funext x y; exact map_zero L
  map_add' _ _ := by funext x y; exact map_add L _ _

omit hp in
theorem transport_nat (L : K →+ E) (i : ℕ) (f : Grid p M K) :
    transport L ((i : K) • f) = (i : E) • transport L f := by
  simp only [Nat.cast_smul_eq_nsmul,map_nsmul]

omit hp in
theorem transport_div (L : K →+ E) (N : ℕ) [NeZero (N : K)] [NeZero (N : E)]
    (f : Grid p M K) :
    transport L ((N : K)⁻¹ • f) = (N : E)⁻¹ • transport L f := by
  have e := transport_nat L N ((N:K)⁻¹ • f)
  rw [smul_inv_smul₀ (NeZero.ne _)] at e
  rw [e, inv_smul_smul₀ (NeZero.ne _)]

omit hp in
theorem tr_power {L : K →+ E} {a : Module.End K (Grid p M K)}
    {b : Module.End E (Grid p M E)} (h : ∀ f, transport L (a f) = b (transport L f))
    (n : ℕ) (f : Grid p M K) :
    transport L ((a ^ n) f) = (b ^ n) (transport L f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

omit hp in
theorem tr_A (L : K →+ E) (f : Grid p M K) :
    transport L (A p M K f) = A p M E (transport L f) := rfl

variable [NeZero (p : K)] [NeZero (p : E)]

omit hp in
theorem tr_div (L : K →+ E) (f : Grid p M K) :
    transport L (((p^M:ℕ) : K)⁻¹ • f) = ((p^M:ℕ) : E)⁻¹ • transport L f := by
  have : NeZero ((p^M:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero ((p^M:ℕ) : E) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  exact transport_div _ _ f

theorem tr_P (L : K →+ E) (f : Grid p M K) :
    transport L (P p M K f) = P p M E (transport L f) := by
  let g : Grid p M K := fun _ => ∑ i, f i
  change transport L (((p^M:ℕ) : K)⁻¹ • g) = _
  rw [tr_div]
  funext x y
  simp only [P,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,Finset.sum_apply]
  change ((p^M:ℕ):E)⁻¹ * L ((∑ i, f i) y) = _
  rw [Finset.sum_apply,map_sum]
  rfl

omit hp in
theorem tr_inv (L : K →+ E) (f : Grid p M K) :
    transport L (invOn (p^M) (A p M K) f) = invOn (p^M) (A p M E) (transport L f) := by
  simp only [invOn,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,raw,cyc,LinearMap.smul_apply,LinearMap.sum_apply,tr_div,transport_nat,map_sum,
    tr_power (tr_A L)]

theorem tr_S (L : K →+ E) (n : ℕ) (f : Grid p M K) :
    transport L (S (A p M K) (P p M K) (invOn (p^M) (A p M K)) n f) =
      S (A p M E) (P p M E) (invOn (p^M) (A p M E)) n (transport L f) := by
  simp only [S,Module.End.mul_apply,tr_P,tr_power (tr_A L),tr_inv]

theorem tr_R (L : K →+ E) (n : ℕ) (f : Grid p M K) :
    transport L (R (A p M K) (P p M K) (invOn (p^M) (A p M K)) n f) =
      R (A p M E) (P p M E) (invOn (p^M) (A p M E)) n (transport L f) := by
  simp only [R,Module.End.mul_apply,tr_P,tr_power (tr_A L),tr_inv]

theorem transport_mem {w u v : ℤ_[p]} {j : ℕ} {c : Bool} (L : K →+ E)
    {f : Grid p M K} (h : f ∈ inputs j c K w u v M) :
    transport L f ∈ inputs j c E w u v M := by
  have hh := tr_power (tr_power (tr_A (p := p) (M := M) L) (p^4))
  have hs (n : ℕ) := tr_power (tr_S (p := p) (M := M) L n)
  simp only [inputs,system_iff,comparisons] at h ⊢
  obtain ⟨a,b,d,e⟩ := h
  have tr {x y : Grid p M K} (e : x=y) := congrArg (transport L) e
  refine ⟨?_,?_,?_,fun h => ⟨?_,?_⟩⟩
  · simpa only [tr_P] using tr a
  · simpa only [LinearMap.sum_apply,map_sum,hh,map_zero] using tr b
  · simpa only [hs] using tr d
  · simpa only [tr_R,tr_S] using tr (e h).1
  · simpa only [tr_R,tr_S] using tr (e h).2

end PadicBetti.Affine
