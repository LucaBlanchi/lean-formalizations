module
public import Proofs.Deriv
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)


def planeMap (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (a b c d : K) :
    (K × K) →ₗ[ZMod p] (K × K) where
  toFun x := (a*x.1+b*x.2,c*x.1+d*x.2)
  map_add' x y := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' t x := by apply Prod.ext <;> simp [smul_add]

theorem rotate {L : (K × K) →ₗ[ZMod p] ZMod p} (h : L ≠ 0) :
    ∃ M N : (K × K) →ₗ[ZMod p] (K × K), (∀ x, D.g (M x).2 = L x) ∧
      (∀ x y, det (M x) (M y) = det x y) ∧
      (∀ x y, det (N x) y = det x (M y)) ∧ ∀ x y, det x (N y) = det (M x) y := by
  obtain ⟨c,hc⟩ := (duality D.g D.g_ne).2 (L.comp (LinearMap.inl _ _ _))
  obtain ⟨d,hd⟩ := (duality D.g D.g_ne).2 (L.comp (LinearMap.inr _ _ _))
  have hg (x : K × K) : D.g (c*x.1+d*x.2) = L x := by
    rw [map_add,show D.g (c*x.1) = L (x.1,0) from DFunLike.congr_fun hc x.1,
      show D.g (d*x.2) = L (0,x.2) from DFunLike.congr_fun hd x.2,← map_add]
    simp
  obtain ⟨a,b,hab⟩ : ∃ a b : K, a*d - b*c = 1 := by
    by_cases hn : c = 0
    · have h' : d ≠ 0 := by
        intro he
        apply h
        apply LinearMap.ext
        intro x
        rw [← hg,hn,he]; simp
      exact ⟨d⁻¹,0,by simp [h']⟩
    exact ⟨0,-c⁻¹,by simp [hn]⟩
  refine ⟨planeMap p a b c d,planeMap p d (-b) (-c) a,hg,?_,?_,?_⟩
  · intro x y
    simp only [det,planeMap,LinearMap.coe_mk,AddHom.coe_mk]
    linear_combination (x.1*y.2-y.1*x.2) * hab
  · intro x y
    simp [det,planeMap]; ring
  · intro x y
    simp [det,planeMap]; ring

theorem solve (r : K) {L : (K × K) →ₗ[ZMod p] ZMod p} (h : L ≠ 0) :
    ∃ S : (K × K) →ₗ[ZMod p] (K × K), ∀ x y, L x = 0 → L y = 0 →
      let t := det (S x) y + det x (S y)
      D.f t = 0 ∧ D.f (D.α * t + r * det x y) = 0 := by
  obtain ⟨M,N,hM,hdet,h1,h2⟩ := D.rotate h
  refine ⟨N.comp ((D.firstOrder r).comp M),fun x y hx hy => ?_⟩
  simp only [LinearMap.comp_apply,h1,h2,← hdet x y]
  exact D.correction r (M x) (M y) ((hM x).trans hx) ((hM y).trans hy)

