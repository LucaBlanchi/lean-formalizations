module
public import Proofs.Patch
public import Mathlib.Tactic.Group
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set
open scoped commutatorElement


def cn (T : U) (n : ℤ) (f : U) : U := T^n * f * (T^n)⁻¹
def cell (T : U) (s : Set ℝ) (n : ℤ) := act (T^n) '' s
variable {T f : U} {s : Set ℝ} {a b l u : ℝ}

@[simp] theorem cell_zero (T : U) (s : Set ℝ) : cell T s 0 = s := by
  simp [cell,show act 1=id from rfl]

@[simp] theorem cn_zero (T f : U) : cn T 0 f = f := by simp [cn]
theorem cn_add (T : U) (n m : ℤ) (f : U) : cn T n (cn T m f) = cn T (n+m) f := by
  simp only [cn,zpow_add];group
theorem cell_add (T : U) (s : Set ℝ) (n m : ℤ) :
    cell T (cell T s m) n = cell T s (n+m) := by
  rw [cell,cell,cell,zpow_add,image_image];rfl

theorem On.cn (h : On s f) (T : U) (n : ℤ) : On (cell T s n) (Rot.cn T n f) := h.conj _

theorem outside_left (h : b ≤ a+1) : a ∉ band a b := by
  rintro ⟨n,h1,h2⟩
  by_cases hn : 0 ≤ n
  · linarith [show (0:ℝ) ≤ n by exact_mod_cast hn]
  · linarith [show (n:ℝ) ≤ -1 by exact_mod_cast (show n ≤ -1 by omega)]

theorem outside_right (h : b ≤ a+1) : b ∉ band a b := by
  rintro ⟨n,h1,h2⟩
  by_cases hn : n ≤ 0
  · linarith [show (n:ℝ) ≤ 0 by exact_mod_cast hn]
  · linarith [show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]

theorem fixed_pow (T : U) {x : ℝ} (h : act T x=x) (m : ℤ) : act (T^m) x=x := by
  have H (k : ℕ) : act (T^k) x=x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_act,h,ih]
  cases m with
  | ofNat n => simpa using H n
  | negSucc n =>
    have e := inv_act (T^(n+1)) x
    rw [H] at e
    simpa using e

def Separates (T : U) (s : Set ℝ) :=
  Pairwise (fun i j => Disjoint (cell T s i) (cell T s j))

theorem shifting (ha : l < a) (hab : a < b) (hb : b < u) (hu : u ≤ l+1) :
    ∃ T : U, On (band l u) T ∧ Separates T (band a b) ∧
        ∀ n : ℤ, cell T (band a b) n ⊆ band l u := by
  obtain ⟨T,ht,he⟩ := bump hu (show a ∈ Ioo l u from ⟨ha,hab.trans hb⟩) ⟨ha.trans hab,hb⟩
  let z (n : ℤ) := act (T^n) a
  have zs (n : ℤ) : z (n+1) = act (T^n) b := by simp [z,zpow_add,he]
  have zm : StrictMono z := strictMono_int_of_lt_succ fun i => by
    rw [zs]; exact inc _ hab
  have lo (n : ℤ) : l < z n := by
    simpa only [fixed_pow T (ht _ (outside_left hu))] using inc (T^n) ha
  have hi (n : ℤ) : z (n+1) < u := by
    rw [zs];simpa only [fixed_pow T (ht _ (outside_right hu))] using inc (T^n) hb
  have e (n : ℤ) : cell T (band a b) n = band (z n) (z (n+1)) := by
    rw [cell,band_image,zs]
  have sep {m n : ℤ} (h : m < n) :
      Disjoint (cell T (band a b) m) (cell T (band a b) n) := by
    rw [e,e]
    exact band_disjoint (zm.monotone (by omega)) (by linarith [hi n,lo m])
  refine ⟨T,ht,?_,fun n => e n ▸ ?_⟩
  · intro i j h
    rcases lt_or_gt_of_ne h with h|h
    · exact sep h
    · exact (sep h).symm
  · exact band_mono (lo _).le (hi _).le

theorem margins (h : b < a+1) :
    ∃ l u : ℝ, l < a ∧ b < u ∧ u < l+1 := by
  refine ⟨a-(a+1-b)/3,b+(a+1-b)/3,?_⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem many (T : U) (a b : ℝ) (hs : Separates T (band a b)) (v : ℕ → ℤ)
    (hv : Injective v) (p : ℕ → U) (hp : ∀ i, On (band a b) (p i)) :
    ∃ g : U, Assembled (fun i => cell T (band a b) (v i))
      (fun i => cn T (v i) (p i)) g := by
  apply assembly
  · exact fun _ _ h => hs (fun e => h (hv e))
  · intro i x;rw [cell,band_image];exact band_int _ _ _
  · exact fun i => (hp i).cn _ _

theorem series {p : ℕ → U} {v : ℕ → ℤ} {T g : U}
    (h : Assembled (fun i => cell T s (v i)) (fun i => cn T (v i) (p i)) g)
    (m : ℤ) : Assembled (fun i => cell T s (m+v i))
      (fun i => cn T (m+v i) (p i)) (cn T m g) := by
  have he : Assembled (fun i => cell T (cell T s (v i)) m)
      (fun i => cn T m (cn T (v i) (p i))) (cn T m g) := h.shift _
  simpa only [cell_add,cn_add] using he

theorem local_comm (ha : l < a) (hab : a < b) (hb : b < u) (hu : u ≤ l+1)
    (hf : On (band a b) f) :
    ∃ A T : U, On (band l u) A ∧ On (band l u) T ∧ ⁅A,T⁆ = f := by
  obtain ⟨T,ht,hs,hsub⟩ := shifting ha hab hb hu
  let s := band a b
  obtain ⟨A,hA⟩ := many T a b hs (fun i => i) (by intro i j h; simpa using h)
    (fun _ => f) (fun _ => hf)
  have hc := series hA 1
  have he : A = f * cn T 1 A := by
    apply hA.ext
    constructor
    · apply On.mul
      · apply hf.mono
        exact subset_iUnion_of_subset 0 (by simp)
      · apply hc.1.mono
        exact iUnion_subset fun i => subset_iUnion_of_subset (i+1) (by simp [add_comm])
    · intro i x hx
      rw [mul_act]
      cases i with
      | zero =>
        have ho : x ∉ ⋃ j : ℕ, cell T s (1+(j:ℤ)) := by
          intro h
          obtain ⟨j,hj⟩ := mem_iUnion.mp h
          exact Set.disjoint_left.mp (hs (show (↑(0:ℕ):ℤ) ≠ 1+(j:ℤ) by omega)) hx hj
        rw [hc.1 _ ho];simp
      | succ i =>
        have hx' : x ∈ cell T s (1+(i:ℤ)) := by simpa [add_comm] using hx
        have hn : act (cn T 1 A) x ∉ s := by
          have ha' : On (cell T s (1+(i:ℤ))) (cn T (1+(i:ℤ)) f) := hf.cn _ _
          rw [hc.2 i x hx']
          have h := Set.disjoint_left.mp (hs (show 1+(i:ℤ) ≠ 0 by omega)) (ha'.inside hx')
          simpa using h
        rw [hf _ hn,hc.2 i x hx'];simp [add_comm]
  refine ⟨A,T,hA.1.mono (iUnion_subset fun _ => hsub _),ht,?_⟩
  rw [commutatorElement_def]
  rw [show A*T*A⁻¹*T⁻¹ = A*(cn T 1 A)⁻¹ by simp [cn,mul_assoc]]
  exact mul_inv_eq_iff_eq_mul.mpr he

end DiagonalAmalgam.Rot
end
