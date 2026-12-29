module
public import Proofs.Cut
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

variable {A : Submodule (ZMod p) (K × K)} {B : AddSubgroup (Z p)}
abbrev slice (D : Data p K) (d : K) (A : Submodule (ZMod p) (K × K)) (B : AddSubgroup (Z p)) :=
  { U : Subgroup (D.G d) // image U = A ∧ cut U = B }

structure Fit (D : Data p K) (d e : K) (A : Submodule (ZMod p) (K × K)) (B : AddSubgroup (Z p)) where
  f : D.G d ≃ D.G e
  base : ∀ x, (f x).π = x.π
  fix : ∀ x, x.π = 0 → f x = changeLift D d e x
  mul : ∀ x y, x.π ∈ A → y.π ∈ A → f (x*y) = f x * f y
  norm : ∀ U : slice D d A B, ∀ T : slice D e A B, (∀ x, x ∈ U.val ↔ f x ∈ T.val) →
    ∀ y, y ∈ Subgroup.normalizer (U.val : Set (D.G d)) ↔ f y ∈ Subgroup.normalizer (T.val : Set (D.G e))

theorem inA (U : slice D d A B) {x : D.G d} (hx : x ∈ U.val) : x.π ∈ A :=
  U.property.1 ▸ π_mem hx

theorem fit_exists (D : Data p K) (d e : K) (ha : A ≠ ⊤) (B : AddSubgroup (Z p)) :
    Nonempty (Fit D d e A B) := by
  by_cases hz : A = ⊥
  · have H (x : K × K) (hx : x ∈ A) : x = 0 := by rwa [hz,Submodule.mem_bot] at hx
    refine ⟨⟨changeLift D d e, fun _ => rfl,fun _ _ => rfl,fun x _ hx _ =>
      cl_mul _ _ (Or.inl (H _ hx)),?_⟩⟩
    intro U T h y
    rw [norm_iff,norm_iff]
    have he (x : D.G d) (hx : x ∈ U.val) :
        D.b d x.v y.v ∈ cut U.val ↔ D.b e (changeLift D d e x).v (changeLift D d e y).v ∈ cut T.val := by
      rw [U.property.2,T.property.2,cl_v,cl_v,cl_comm (e := e) (H _ (inA U hx)) y]
    constructor
    · intro hg x hx
      obtain ⟨x,rfl⟩ := (changeLift D d e).surjective x
      exact (he x ((h x).mpr hx)).mp (hg _ ((h x).mpr hx))
    exact fun hg x hx => (he x hx).mpr (hg _ ((h x).mp hx))
  obtain ⟨M,hm,hA,hN⟩ : ∃ M : Submodule (ZMod p) (K × K), M ≠ ⊤ ∧ A ≤ M ∧
      (B = ⊤ ∨ ∀ (u : K) (U : slice D u A B) (y : D.G u),
        y ∈ Subgroup.normalizer (U.val : Set (D.G u)) → y.π ∈ M) := by
    by_cases hb : B = ⊤
    · exact ⟨A,ha,le_rfl,Or.inl hb⟩
    obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    have H (u : K) (U : slice D u A B) (y : D.G u)
        (hy : y ∈ Subgroup.normalizer (U.val : Set (D.G u))) : y.π ∈ limit D w B := by
      rw [← U.property.2]
      exact in_limit (by rwa [U.property.1]) hy
    by_cases hex : ∃ u : K, Nonempty (slice D u A B)
    · obtain ⟨u,⟨U⟩⟩ := hex
      refine ⟨limit D w B,limit_ne D hw' hb,?_,Or.inr H⟩
      rw [← U.property.1]
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact H _ U _ (Subgroup.le_normalizer hy)
    exact ⟨A,ha,le_rfl,Or.inr fun u U => (hex ⟨u,⟨U⟩⟩).elim⟩
  obtain ⟨L,hL,hM⟩ := M.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hm)
  obtain ⟨S,t,ht,h⟩ := D.correct d e hL
  let F := move D d e S t
  have H (x y : D.G d) (hx : x.π ∈ M) (hy : y.π ∈ M) :
      F (x*y) = F x * F y := mv_mul S t x y (h _ _ (hM hx) (hM hy))
  refine ⟨⟨F,fun x => mv_π S t x, fun _ hx => mv_P S t ht hx,
    fun x y hx hy => H x y (hA hx) (hA hy),?_⟩⟩
  intro U T hF y
  rcases hN with hb|hN
  · simp [norm_iff,U.property.2,T.property.2,hb]
  have HE (hy : y.π ∈ M) : y ∈ Subgroup.normalizer (U.val : Set (D.G d)) ↔
      F y ∈ Subgroup.normalizer (T.val : Set (D.G e)) := by
    rw [norm_iff,norm_iff,U.property.2,T.property.2]
    have hB (x : D.G d) (hx : x ∈ U.val) :
        D.b d x.v y.v = D.b e (F x).v (F y).v := by
      have ha := hA (inA U hx)
      have hh := congrArg F (swap x y)
      rw [H _ _ ha hy,H _ _ (by rw [π_cen]; exact M.zero_mem)
        (by rw [π_mul]; exact M.add_mem hy ha), H _ _ hy ha,swap (F x) (F y)] at hh
      have hz := congrArg G.z (mul_right_cancel hh)
      simpa only [F,mv_z,π_cen,ht,add_zero,cen_z] using hz.symm
    constructor
    · intro hn z hz
      obtain ⟨x,rfl⟩ := F.surjective z
      have hx := (hF x).mpr hz
      rw [← hB x hx]
      exact hn x hx
    intro hn x hx
    rw [hB x hx]
    exact hn _ ((hF x).mp hx)
  exact ⟨fun hy => (HE (hN d U y hy)).mp hy,fun hy =>
    (HE (by simpa only [F,mv_π] using hN e T (F y) hy)).mpr hy⟩

