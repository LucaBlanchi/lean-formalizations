module
public import Proofs.Pencil.Isometry
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Silent (K : Type) [Field K] [Module K V] [Module K W] (x y : V) (l m : W) :=
  ∀ g : Dual K V, g x • l + g y • m = 0

variable {b c : Net K V W} {f : V ≃ V} {x y : V} {l m : W}

theorem Silent.map (h : Silent K x y l m) (T : V ≃ₗ[K] V) :
    Silent K (T x) (T y) l m := fun g => h (g.comp T.toLinearMap)

theorem Silent.symm (h : Silent K x y l m) : Silent K y x m l :=
  fun g => by rw [add_comm,h]

theorem Silent.zero (h : Silent K x y l m) (hx : ¬∃ a : K, a • y = x) : l = 0 := by
  obtain ⟨g,hg,hz⟩ := apart hx
  simpa [hg,hz] using h g

theorem Silent.prop (h : Silent K x y l m) (hy : y ≠ 0) {a : K} (ha : a • y = x) :
    m = -(a • l) := by
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K hy
  exact eq_neg_of_add_eq_zero_left (by simpa [← ha,hg,add_comm] using h g)

variable [FiniteDimensional K V]

theorem match_prop (ha : Aligned b c) (hf : Matches b c f)
    (h : Silent K x y l m) (hy : y ≠ 0) {a : K} (e : a • y = x) :
    ∃ T : V ≃ₗ[K] V, iso (b l) (c l) T ∧ iso (b m) (c m) T ∧ T x = f x ∧ T y = f y := by
  obtain ⟨T,ht,he⟩ := pinpoint ha hf l y
  refine ⟨T,ht,?_,by rw [← e,map_smul,he,hf.1],he⟩
  intro u v
  rw [h.prop hy e,← neg_smul]
  rw [map_smul,map_smul]
  change (-a) * ((c l).val (T u) (T v)) = (-a) * ((b l).val u v)
  rw [ht]

theorem match_silent (ha : Aligned b c) (hf : Matches b c f) (h : Silent K x y l m) :
    ∃ T : V ≃ₗ[K] V, iso (b l) (c l) T ∧ iso (b m) (c m) T ∧ T x = f x ∧ T y = f y := by
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · obtain ⟨T,u,v⟩ := ha l m
      exact ⟨T,u,v,by simp [hx,hf.1.zero],by simp [hf.1.zero]⟩
    obtain ⟨T,u,v,e,d⟩ := match_prop ha hf h.symm hx (zero_smul _ _)
    exact ⟨T,v,u,d,e⟩
  by_cases hx : ∃ a : K, a • y = x
  · obtain ⟨a,e⟩ := hx
    exact match_prop ha hf h hy e
  have hn : ¬∃ a : K, a • x = y := by
    rintro ⟨a,rfl⟩
    have hu : a ≠ 0 := by intro hz; simp [hz] at hy
    exact hx ⟨a⁻¹,inv_smul_smul₀ hu x⟩
  obtain ⟨T,u,v⟩ := two_points hf.1 x y
  exact ⟨T,by simp [h.zero hx,iso],by simp [h.symm.zero hn,iso],u,v⟩

end WordTests.Pencil
