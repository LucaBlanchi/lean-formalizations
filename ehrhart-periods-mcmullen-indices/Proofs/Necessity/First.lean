module
public import Proofs.Necessity.Codim

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

end EhrhartCaps.Nec

namespace EhrhartCaps

/-- Least positive period of each coefficient, including the leading one. -/
def FirstPeriods {d : ℕ} (p : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∃ c : ℕ → ℕ → ℚ,
    (∀ n, L P n = ∑ i ∈ Finset.range (d+1), c i n * (n:ℚ)^i) ∧
    ∀ i ≤ d, IsLeast {k : ℕ | 0 < k ∧ ∀ n, c i (n+k) = c i n} (p i)

/-- Least common positive scale for the affine spans of the faces of each dimension. -/
def FirstIndices {d : ℕ} (m : ℕ → ℕ) (P : Set (Fin d → ℝ)) : Prop :=
  ∀ j ≤ d, IsLeast {k : ℕ | 0 < k ∧ ∀ F, Face P F → dim F = j → Meets F k} (m j)

end EhrhartCaps

namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical
variable {d D j : ℕ} {p m : ℕ → ℕ} {P : Set (Fin d → ℝ)}

theorem first_dvd {R : ℕ → Prop} {a : ℕ} (ha : IsLeast {k | 0 < k ∧ R k} a)
    (sub : ∀ n, a < n → R n → R (n-a)) {n : ℕ} (hn : 0 < n) (h : R n) : a ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : a ≤ n := ha.2 (show n ∈ {k | 0 < k ∧ R k} from ⟨hn,h⟩)
    rcases e.eq_or_lt with he|hl
    · exact dvd_of_eq he
    have := ha.1.1
    have hd := ih (n-a) (by omega) (by omega) (sub n hl h)
    simpa [Nat.sub_add_cancel e] using dvd_add hd (dvd_refl a)

theorem exact_periods {a : ℕ} {u : ℕ → ℚ}
    (ha : IsLeast {k : ℕ | 0 < k ∧ ∀ n, u (n+k) = u n} a) (k) :
    (∀ n,u (n+k) = u n) ↔ a ∣ k := by
  constructor
  · intro h
    rcases k.eq_zero_or_pos with rfl|hp
    · exact dvd_zero _
    refine first_dvd (R:=fun k => ∀ n,u (n+k) = u n) ha ?_ hp h
    intro l hl e n
    rw [← ha.1.2 (n+(l-a)),show n+(l-a)+a=n+l by omega,e]
  rintro ⟨t,rfl⟩ n
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ,← add_assoc,ha.1.2,ih]

theorem meets_sub {F : Set (Fin d → ℝ)} {a b : ℕ}
    (h : a < b) (ha : Meets F a) (hb : Meets F b) : Meets F (b-a) := by
  obtain ⟨x,hx,gx⟩ := ha
  obtain ⟨y,hy,gy⟩ := hb
  let c := ((b-a:ℕ):ℝ)
  have hc : c ≠ 0 := by unfold c;exact_mod_cast (Nat.sub_pos_of_lt h).ne'
  let A := affineSpan ℝ F
  have t : y-x ∈ A.direction := A.vsub_mem_direction hy hx
  have z := A.vadd_mem_of_mem_direction (A.direction.smul_mem ((b:ℝ)/c) t) hx
  refine ⟨_,z,?_⟩
  change Grid (c • (((b:ℝ)/c) • (y-x) + x))
  rw [smul_add,smul_smul,mul_div_cancel₀ _ hc,smul_sub,
    show c = (b:ℝ)-a by unfold c;rw [Nat.cast_sub h.le],sub_smul]
  convert gy.sub gx using 1
  abel

theorem exact_indices (hm : FirstIndices m P) : Indices m P := by
  intro i hi n hn
  rw [Fintype.card_fin] at hi
  constructor
  · exact first_dvd (R:=fun k => ∀ F, Face P F → dim F = i → Meets F k)
      (hm i hi) (fun _ lt h F hf e => meets_sub lt ((hm i hi).1.2 F hf e) (h F hf e)) hn
  intro hd F hf e
  obtain ⟨x,hx,g⟩ := (hm i hi).1.2 F hf e
  exact ⟨x,hx,enlarge g hd⟩

theorem standard_indices (hi : Indices m P) (pos : ∀ i ≤ d, 0 < m i) : FirstIndices m P := by
  intro j hj
  have e := hi j (by simpa)
  exact ⟨⟨pos j hj,(e _ (pos j hj)).mpr dvd_rfl⟩,
    fun k hk => Nat.le_of_dvd hk.1 ((e k hk.1).mp hk.2)⟩

end EhrhartCaps.Nec
