module
public import Proofs.Wilson.Pair
public import Proofs.Wilson.Basis
@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

variable [FiniteDimensional F K]

omit [FiniteDimensional F K] in
theorem cross {S T : K ≃ₗ[F] K} (h : ∀ x y, L (S x*T y) = L (x*y)) (x y : K)
    (hx : S (a*x) = b * S x) (l : F × F) :
    L (ev b l * (S x * T y)) = L (ev a l * (x*y)) := by
  have eq (z u v : K) :
      L (ev z l * (u*v)) = l.1 * L (u*v) + l.2 * L (z*u*v) := by
    rw [ev,add_mul,mul_assoc (algebraMap F K l.2),← mul_assoc z,
      ← Algebra.smul_def,← Algebra.smul_def,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [eq,eq a,← hx,h,h]

theorem localIso (hl : L ≠ 0) (hp : (finrank F K).Prime) (ha : Outside F a) (hb : Outside F b)
    (f : Dual F (K × K)) (hf : f ≠ 0) :
    ∃ P : (K × K) ≃ₗ[F] (K × K), (∀ x, f (P x) = f x) ∧
      ∀ x y, f x = 0 → f y = 0 →
        bracket (net L b) (P x) (P y) = bracket (net L a) x y := by
  obtain ⟨S,l,hn,hs⟩ := partial_eq hp ha hb
  obtain ⟨T,ht⟩ := contra hl S
  obtain ⟨R,hr,hd⟩ := rotate hn f hf
  let m := l.comp S.symm.toLinearMap
  have hm : m ≠ 0 := by
    intro e
    apply hn
    ext x
    simpa [m] using DFunLike.congr_fun e (S x)
  obtain ⟨Q,hq,hc⟩ := rotate hm f hf
  let P := R.trans ((S.prodCongr T).trans Q.symm)
  have he (x : K × K) : Q (P x) = (S (R x).1,T (R x).2) := Q.apply_symm_apply _
  refine ⟨P,fun x => ?_,fun x y hx hy => ?_⟩
  · rw [← hq,he,← hr x]
    simp [m]
  apply LinearMap.ext; intro l
  rw [br,br,← hc,he,he,← hd x y]
  simp only [det,mul_sub,map_sub]
  rw [mul_comm (T (R x).2),mul_comm (R x).2,
    cross ht _ _ (hs _ ((hr x).trans hx)),cross ht _ _ (hs _ ((hr y).trans hy))]

end WordTests.Wilson
