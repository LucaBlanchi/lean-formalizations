module

public import Proofs.Compress

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {T : ℕ} {η : K} {h a P : Module.End K V}

def inverseSum (T : ℕ) (η : K) (a : Module.End K V) : Module.End K V :=
  (η-1)⁻¹ • ∑ i ∈ Finset.range T, a ^ i

theorem inverse_sum (d : Relations T η h a P) (he : η ≠ 1) :
    (a-1) * inverseSum T η a = 1 ∧ inverseSum T η a * (a-1) = 1 := by
  have e : (η-1)⁻¹ • (a^T - 1) = 1 := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, d.periodic, Module.End.one_apply]
    rw [show η • x - x = (η-1) • x by rw [sub_smul, one_smul],
      inv_smul_smul₀ (sub_ne_zero.mpr he)]
  unfold inverseSum
  rw [mul_smul_comm, mul_geom_sum, e, smul_mul_assoc, geom_sum_mul, e]
  exact ⟨rfl,rfl⟩

def S (a P L : Module.End K V) (v : ℕ) : Module.End K V := P * a^v * L
def R (a P L : Module.End K V) (v : ℕ) : Module.End K V := P * a^(v+1) * (L*L)

variable {L : Module.End K V} (d : Relations T η h a P) (he : η ≠ 1) (hL : (a-1)*L=1)
include hL in
theorem inverse_relation (x : V) : a (L x) = L x + x := by
  have e := DFunLike.congr_fun hL x
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply] at e
  exact (sub_eq_iff_eq_add'.mp e)

include hL in
theorem S_succ (x : V) (i : ℕ) :
    S a P L (i+1) x = S a P L i x + P ((a^i) x) := by
  simp only [S,Module.End.mul_apply,pow_succ,inverse_relation hL,map_add]

include d hL in
theorem S_const {x : V} (hx : P x = x) {i : ℕ} (hi : 0 < i) (hi' : i ≤ T) :
    S a P L i x = S a P L 0 x + x := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [S_succ hL]
    by_cases h : i = 0
    · simp [h,hx]
    · rw [d.vanish hx (by omega) (by omega), add_zero, ih (by omega) (by omega)]

include d in
theorem S_periodic (x : V) (k r : ℕ) :
    S a P L (k*T+r) x = η^k • S a P L r x := by
  simp only [S,Module.End.mul_apply,d.periodic_pow,map_smul]

include d he hL in
theorem S_zero (hT : 0 < T) {x : V} (hx : P x = x) :
    S a P L 0 x = (η-1)⁻¹ • x := by
  have e := S_const d hL hx hT le_rfl
  have e' : S a P L T x = η • S a P L 0 x := by
    simpa using S_periodic (L := L) d x 1 0
  rw [e'] at e
  rw [eq_inv_smul_iff₀ (sub_ne_zero.mpr he), sub_smul, one_smul, e, add_sub_cancel_left]

include d he hL in
theorem S_pos {x : V} (hx : P x = x) {i : ℕ} (hi : 0 < i) (hi' : i ≤ T) :
    S a P L i x = (η/(η-1)) • x := by
  rw [S_const d hL hx hi hi', S_zero d he hL (by omega) hx, div_eq_mul_inv, mul_smul]
  have e := smul_inv_smul₀ (sub_ne_zero.mpr he) x
  rw [sub_smul, one_smul] at e
  exact (sub_eq_iff_eq_add'.mp e).symm

include d he hL in
theorem S_formula {x : V} (hx : P x = x) (k : ℕ) {r : ℕ} (hr : 0 < r) (hr' : r ≤ T) :
    S a P L (k*T+r) x = (η^(k+1)/(η-1)) • x := by
  rw [S_periodic d, S_pos d he hL hx hr hr', pow_succ, mul_div_assoc, mul_smul]

include hL in
theorem R_succ (x : V) (i : ℕ) :
    R a P L (i+1) x = R a P L i x + S a P L (i+1) x := by
  unfold R S
  rw [pow_succ a (i+1)]
  simp only [Module.End.mul_apply,inverse_relation hL,map_add]

include d in
theorem R_periodic (x : V) (k r : ℕ) :
    R a P L (k*T+r) x = η^k • R a P L r x := by
  simp only [R,Module.End.mul_apply, add_assoc,d.periodic_pow,map_smul]

include d he hL in
theorem R_affine {x : V} (hx : P x = x) {i : ℕ} (hi : i ≤ T) :
    R a P L i x = R a P L 0 x + ((i : K) * (η/(η-1))) • x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [R_succ hL, S_pos d he hL hx (by omega) hi, ih (by omega),
      Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]

include d he hL in
theorem R_zero {x : V} (hx : P x = x) :
    R a P L 0 x = ((T : K)*η/(η-1)^2) • x := by
  have e := R_affine d he hL hx le_rfl
  have e' : R a P L T x = η • R a P L 0 x := by
    simpa using R_periodic (L := L) d x 1 0
  rw [e'] at e
  rw [show (T : K)*η/(η-1)^2 = (η-1)⁻¹ * (T * (η/(η-1))) by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring, mul_smul,
    eq_inv_smul_iff₀ (sub_ne_zero.mpr he), sub_smul, one_smul, e, add_sub_cancel_left]

include d he hL in
theorem R_formula {x : V} (hx : P x = x) (k : ℕ) {r : ℕ} (hr' : r ≤ T) :
    R a P L (k*T+r) x = (η^(k+1) * (T-r+(r : K)*η)/(η-1)^2) • x := by
  rw [R_periodic d, R_affine d he hL hx hr', R_zero d he hL hx, ← add_smul, ← mul_smul]
  congr 1
  have h : η - 1 ≠ 0 := sub_ne_zero.mpr he
  field_simp
  ring

end PadicBetti
