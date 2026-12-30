module

public import Proofs.Quasimorphism

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G H D : Type} [Group G] [Group D] [Group H]

variable {I : Type} [Fintype I]

def Values (U : Subgroup G) (x : I → G) (s : I → ℝ) (c : ℝ) : Set ℝ :=
  {v | ∃ f, Homogeneous U f c ∧ v = ∑ i, s i * f (x i)}

def Null (U : Subgroup G) (x : I → G) (s : I → ℝ) := Values U x s 0 = {0}

def scl (U : Subgroup G) (x : I → G) (s : I → ℝ) :=
  sSup (Values U x s 1) / 2

def triple (a x y : G) := a * (x⁻¹*y) * a⁻¹ * (x⁻¹*y)⁻¹

def Preserves (U : Subgroup G) (V : Subgroup H) (e : G ≃ H) :=
  (∀ x, x ∈ U ↔ e x ∈ V) ∧
  (∀ f c, Homogeneous V f c ↔ Homogeneous U (f ∘ e) c) ∧
  (∀ (T : Type) [Fintype T] (x : T → G) (s : T → ℝ),
    (∀ i, x i ∈ U) → (∀ c, Values U x s c = Values V (e ∘ x) s c) ∧
    (Null U x s ↔ Null V (e ∘ x) s) ∧ scl U x s = scl V (e ∘ x) s) ∧
  ∀ a ∈ U, ∀ x ∈ U, ∀ y ∈ U,
    scl U (fun _ : Unit => triple a x y) (fun _ => 1) =
      scl V (fun _ : Unit => triple (e a) (e x) (e y)) (fun _ => 1)

variable {f : H → ℝ} {U : Subgroup G} {V : Subgroup H} {c : ℝ}

lemma Homogeneous.transfer (h : Homogeneous V f c) {p : H →* D}
    (he : ∃ x ∈ V, ∃ n : ℕ, 1 < n ∧ ∀ g, p g = 1 → x*g = g^n*x)
    (e : G → H) (hU : ∀ x ∈ U, e x ∈ V) (q : G →* D) (hq : ∀ x, p (e x) = q x) :
    Homogeneous U (f ∘ e) c := by
  constructor
  · intro x hx n
    exact (h.flat he _ _ (hU _ (U.pow_mem hx n)) (V.pow_mem (hU _ hx) n)
      (by rw [hq,map_pow,map_pow,hq])).trans (h.1 _ (hU _ hx) _)
  intro x hx y hy
  have hh := h.flat he _ _ (hU _ (U.mul_mem hx hy)) (V.mul_mem (hU _ hx) (hU _ hy))
    (by rw [hq,map_mul,map_mul,hq,hq])
  simp only [Function.comp_apply,hh]
  exact h.2 _ (hU _ hx) _ (hU _ hy)

lemma transfer_values (e : G ≃ H)
    (h : ∀ f c, Homogeneous V f c ↔ Homogeneous U (f ∘ e) c) (x : I → G) (s : I → ℝ) (c : ℝ) :
    Values U x s c = Values V (e ∘ x) s c := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨f ∘ e.symm,(h _ _).mpr ?_,?_⟩
    · simpa [Function.comp_def] using hf
    simp
  rintro ⟨f,hf,rfl⟩
  exact ⟨_,(h _ _).mp hf,rfl⟩

end ProfiniteFibres.Bounded
