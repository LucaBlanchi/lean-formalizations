module
public import Proofs.Pencil.Fibre
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

abbrev Plane (K : Type) [Field K] := {S : Submodule K (Three K) // finrank K S = 2}
abbrev Normal (K : Type) [Field K] := Dual K (Three K)
abbrev Family (K : Type) [Field K] (r : ℕ) := Net K (Space K r) (Three K)

def plane (n : Normal K) (hn : n ≠ 0) : Plane K :=
  ⟨LinearMap.ker n, by
    have e := LinearMap.finrank_range_add_finrank_ker n
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hn)] at e
    simp [Three] at e
    exact Nat.add_left_cancel (show 1 + finrank K (LinearMap.ker n) = 1 + 2 from e)⟩

theorem onPlane (x y : Three K) : ∃ S : Plane K, x ∈ S.val ∧ y ∈ S.val ∧
    ∃ n : Normal K, ∃ hn : n ≠ 0, plane n hn = S := by
  let L : Normal K →ₗ[K] (K × K) := (Dual.eval K (Three K) x).prod (Dual.eval K (Three K) y)
  have he : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simp [Normal,Three,finrank_prod])
  obtain ⟨n,hn,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  change (n x,n y) = (0,0) at hn
  exact ⟨plane n h,(Prod.mk.inj hn).1,(Prod.mk.inj hn).2,n,h,rfl⟩

def axes (S : Plane K) : (K × K) ≃ₗ[K] S.val :=
  LinearEquiv.ofFinrankEq (R := K) _ _ (by rw [S.property]; simp [finrank_prod])
def axis (S : Plane K) : K × K →ₗ[K] Three K :=
  S.val.subtype.comp (axes S).toLinearMap

theorem axis_inj (S : Plane K) : Function.Injective (axis S) :=
  S.val.subtype_injective.comp (axes S).injective

def first (S : Plane K) := axis S (1,0)
def second (S : Plane K) := axis S (0,1)

theorem axis_eq (S : Plane K) (a b : K) :
    a • first S + b • second S = axis S (a,b) := by
  simp [first,second,← map_smul,← map_add,Prod.smul_mk]

theorem axis_ne (S : Plane K) (t : K) : first S + t • second S ≠ 0 := by
  intro h
  have he := axis_eq S 1 t
  rw [one_smul,h] at he
  have := axis_inj S (he.symm.trans (map_zero _).symm)
  simp at this

theorem span_plane {S : Plane K} {x : Three K} (hx : x ∈ S.val) :
    ∃ a b : K, x = a • first S + b • second S := by
  obtain ⟨⟨a,b⟩,h⟩ := (axes S).surjective ⟨x,hx⟩
  exact ⟨a,b,by rw [axis_eq]; exact (congrArg Subtype.val h).symm⟩

def restriction (S : Plane K) : Family K r →ₗ[K] Pair K r :=
  (LinearMap.applyₗ (R := K) (first S)).prod (LinearMap.applyₗ (R := K) (second S))

theorem plane_surj (S : Plane K) : Function.Surjective (restriction (r := r) S) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (axis S)
    (LinearMap.ker_eq_bot.mpr (axis_inj S))
  rintro ⟨D,E⟩
  let L : K × K →ₗ[K] Form K (Space K r) :=
    (LinearMap.fst K K K).smulRight D + (LinearMap.snd K K K).smulRight E
  refine ⟨L.comp g,?_⟩
  change (L (g (axis S (1,0))),L (g (axis S (0,1)))) = _
  rw [show ∀ x, g (axis S x) = x from fun x => LinearMap.congr_fun hg x]
  simp [L,show ∀ x, g (axis S x) = x from fun x => LinearMap.congr_fun hg x]

end WordTests.Pencil
