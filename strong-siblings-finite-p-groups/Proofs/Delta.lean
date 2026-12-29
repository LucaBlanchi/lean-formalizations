module
public import Proofs.Plane
public import Proofs.Split
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)

abbrev EndK (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :=
  (K × K) →ₗ[ZMod p] (K × K)

def shear (S : EndK p K) (x : V p K) := x + small p (S (bar p x))
@[simp] theorem bar_shear (S : EndK p K) (x : V p K) : bar p (shear S x) = bar p x := by
  simp [shear]
@[simp] theorem shear_zero (S : EndK p K) : shear S 0 = 0 := by simp [shear]
theorem shear_add (S : EndK p K) (x y : V p K) : shear S (x+y) = shear S x + shear S y := by
  simp [shear]; abel

def err (d e : K) (S : EndK p K) (x y : K × K) :=
  let a := (S x).1 * y.2 + x.1 * (S y).2
  small p (D.f a,D.f (D.α*a+(e-d)*(x.1*y.2)))

theorem shear_mul (x y : W p K) (a b : K) :
    (x + inc p a) * (y + inc p b) = x*y + inc p (a*red p y + red p x*b) := by
  simp [mul_add,add_mul]; abel

theorem shear_c (d e : K) (S : EndK p K) (x y : V p K) :
    D.c e (shear S x) (shear S y) = D.c d x y + D.err d e S (bar p x) (bar p y) := by
  apply Prod.ext
  · simp only [c,shear,Prod.fst_add,Prod.snd_add,small_fst,small_snd,shear_mul,map_add,
      φ_inc,err,bar_fst,bar_snd]
  · have H (a : K) : D.u e * (x.1 * y.2 + inc p a) =
        D.u d * (x.1 * y.2) + inc p (D.α * a + (e-d) * (red p x.1 * red p y.2)) := by
      rw [mul_add,mul_inc,red_u]
      simp only [u,add_mul,inc_mul,map_mul,sub_mul,map_add,map_sub]; abel
    simp only [c,shear,Prod.fst_add,Prod.snd_add,small_fst,small_snd,shear_mul,H,map_add D.φ,
      φ_inc,err,bar_fst,bar_snd]

theorem err_symm (d e : K) {S : EndK p K} {x y : K × K}
    (h : let t := det (S x) y + det x (S y)
         D.f t = 0 ∧ D.f (D.α*t + (e-d)*det x y) = 0) :
    D.err d e S x y = D.err d e S y x := by
  apply congrArg (small p)
  apply Prod.ext
  · change D.f _ = D.f _
    rw [← sub_eq_zero,← map_sub]
    convert h.1 using 2
    unfold det; ring
  · change D.f _ = D.f _
    rw [← sub_eq_zero,← map_sub]
    convert h.2 using 2
    unfold det; ring

theorem correct (d e : K) {L : (K × K) →ₗ[ZMod p] ZMod p} (h : L ≠ 0) :
    ∃ (S : EndK p K) (t : K × K → Z p), t 0 = 0 ∧
      ∀ x y, L x = 0 → L y = 0 → t (x+y) = t x + t y + D.err d e S x y := by
  classical
  obtain ⟨S,hS⟩ := D.solve (e-d) h
  let F : ErrorForm p (LinearMap.ker L) :=
    { E := fun x y => D.err d e S x y
      zero := by intro x; simp [err]; exact map_zero _
      add := by
        intro x y z
        apply Prod.ext <;> simp [err,mul_add] <;> abel
      sym := fun x y => D.err_symm d e (hS x y x.property y.property)
      nil := fun x y => bar_small _ }
  obtain ⟨t,ht,ht'⟩ := F.refinement
  refine ⟨S,fun x => if h : x ∈ LinearMap.ker L then t ⟨x,h⟩ else 0,?_,?_⟩
  · dsimp only; rw [dite_eq_left (Submodule.zero_mem _)]
    exact ht
  intro x y hx hy
  dsimp only; rw [dite_eq_left (show x+y ∈ LinearMap.ker L from (LinearMap.ker L).add_mem hx hy),
      dite_eq_left (show x ∈ LinearMap.ker L from hx),dite_eq_left (show y ∈ LinearMap.ker L from hy)]
  exact ht' ⟨x,hx⟩ ⟨y,hy⟩

