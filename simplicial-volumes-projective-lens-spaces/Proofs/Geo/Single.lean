module

public import Proofs.Geo.Region

/-! The odd sphere has an integral singular generator of cost one, in every dimension. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

lemma sphere_one (k : ℕ) :
    ∃ z : Sc A (Sphere (2*k+2)) (2*k+2), Cheap z 1 ∧ Basis Set.univ z := by
  let b := globe (A:=A) (antipodal (2*k+2)) (k+1)
  have f : Basis Set.univ b := by
    have d := (globe_stage (A:=A) (antipodal (2*k+2)) (by omega : 2*(k+1) ≤ 2*k+2)).basis
    rw [live_all (by omega : 2*k+2 = 2*(k+1))] at d
    exact d
  obtain ⟨H,y,e,h⟩ := collapse (Nat.succ_pos k)
  let g := H.comp (wall _ 1)
  obtain ⟨a,p,_,t,_⟩ := globe_region (A:=A) (by omega : 2*(k+1) ≤ 2*k+2)
  have s : Inside ({y} : Set (Sphere (2*k+2))) (push g (b-a)) := by
    refine t.map (f:=push g) fun x hx => ?_
    rw [push_cell]
    exact carries_cell (fun z => h _ (hx z))
  have v := (deform H e f.2.1).sub (constant_fill (k:=k) y s)
  change Fills Set.univ (push g b - b - push g (b-a)) at v
  rw [map_sub,sub_sub_sub_cancel_left] at v
  refine ⟨_,p.push g,f.replace ?_ v⟩
  have t₁ : bd b = 0 := f.2.1
  obtain ⟨w,_,hw⟩ := v
  change bd _ = 0
  rw [sub_eq_iff_eq_add.mp hw.symm, map_add,bd_bd,t₁,zero_add]

lemma cheap_coeff {B : Type} [CommRing B] (φ : A →+* B) {c : Sc A X n} (p : Cheap c k) :
    Cheap (coeff φ c) k := by
  obtain ⟨f,t,rfl⟩ := p
  refine ⟨fun i => coeff φ (f i),?_,map_sum _ _ _⟩
  intro i
  dsimp only
  rcases t i with e|⟨x,e⟩
  · exact Or.inl (by rw [e,map_zero])
  exact Or.inr ⟨x,by rw [e,coeff_cell]⟩

lemma sphere_projects (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ z : Sc ℤ (Odd r k) (2*k+2), Cheap z 1 ∧
      ∃ a : ℤ, IsUnit a ∧ Rep ((a * ↑r) • oddClass r k) z := by
  obtain ⟨w,t,p⟩ := sphere_one (A:=ℤ) k
  obtain ⟨a,u,e⟩ := (globe_full k r).basis.units p
  let g := πL (allowed_odd k r)
  refine ⟨_,t.push g,a,u,?_,?_⟩
  · change bd (push _ w) = 0
    rw [bd_push,show bd w = 0 from p.2.1,map_zero]
  have f := push_fills (πL (allowed_odd k r)) e
  rw [map_sub,map_smul,push_deckSum,smul_smul] at f
  exact f

lemma size_scalar {D : Type} [NormedField D] (a : D) (z : Sc D X n) :
    size (a • z) = ‖a‖ * size z := by
  by_cases v : a = 0
  · simp [v,size]
  have e : (a • z).support = z.support := by ext x; simp [v]
  simp [size,e,smul_eq_mul,norm_mul,mul_sum]

lemma sign_size {D : Type} [NormedField D] {a : ℤ} (e : IsUnit a) :
    ‖(a : D)‖ = 1 := by
  rcases Int.isUnit_iff.mp e with rfl|rfl <;> simp

lemma rational_upper {p : ℕ} [Fact p.Prime] (r : ℕ) [NeZero r] (k : ℕ) :
    ∃ z : Sc ℚ_[p] (Odd r k) (2*k+2), Rep (oddClass r k) z ∧
      size z ≤ ‖(↑r:ℚ_[p])‖⁻¹ := by
  obtain ⟨w,t,a,u,g⟩ := sphere_projects r k
  let φ := Int.castRingHom ℚ_[p]
  have b := rep_coeff φ g
  rw [coeff_smul,coeff_oddClass,map_mul,map_natCast] at b
  let y := φ a * (↑r:ℚ_[p])
  have v : y ≠ 0 := mul_ne_zero (u.map φ).ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))
  refine ⟨y⁻¹ • coeff φ w,?_,?_⟩
  · have l := rep_smul y⁻¹ b
    change Rep (y⁻¹ • y • _) _ at l
    rwa [smul_smul,inv_mul_cancel₀ v,one_smul] at l
  have s := size_cheap (cheap_coeff φ t)
  rw [size_scalar,norm_inv,show y = (a:ℚ_[p]) * (↑r:ℚ_[p]) from rfl,norm_mul,
    sign_size u,one_mul]
  exact mul_le_of_le_one_right (by positivity) (by simpa using s)

end CyclicBar.Geo
