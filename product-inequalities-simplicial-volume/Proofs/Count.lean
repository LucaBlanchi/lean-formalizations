module

public import Proofs.Pulling

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ} {T : ℝ}

def count (p q n : ℕ) : ℝ :=
  if p = 0 ∨ q = 0 then 0 else (n.choose (p-1) : ℝ)

@[simp] theorem count_nonempty (p q n : ℕ) :
    count (p+1) (q+1) n = (n.choose p : ℝ) := by simp [count]

theorem pascal (e : n+1 = p+q) :
    count (p+1) (q+1) (n+1) = count p (q+1) n + count (p+1) q n := by
  cases p with
  | zero =>
    have : q = n+1 := by omega
    subst q
    simp [count]
  | succ p =>
    cases q with
    | zero =>
      have : n = p := by omega
      subst n
      simp [count]
    | succ q => simp [Nat.choose_succ_succ]

theorem split_tile {L : Box a b (n+2) →ₗ[ℝ] ℝ} (h : Probe L T) (w : Pick a b)
    (x : Fin (p+1) → Fin a) (y : Fin (q+1) → Fin b)
    (i : Fin (p+1)) (j : Fin (q+1)) (e : (x i,y j) = w.get (region x y)) :
    L (tile w (n+2) (p+1) (q+1) x y) =
      (-1:ℝ)^i.val * L (join (x i,y j) (n+1) (tile w (n+1) p (q+1) (x ∘ i.succAbove) y)) +
      (-1:ℝ)^p * ((-1:ℝ)^j.val * L
        (join (x i,y j) (n+1) (tile w (n+1) (p+1) q x (y ∘ j.succAbove)))) := by
  have E1 (l : Fin (p+1)) (ne : l ≠ i) : L (join (w.get (region x y)) (n+1)
      (tile w (n+1) p (q+1) (x ∘ l.succAbove) y)) = 0 := by
    refine h.other w _ _ _ (face_rows _ _ l) ?_
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq ne.symm
    rw [←e,←hk]
    exact mem_region (x ∘ l.succAbove) y k j
  have E2 (l : Fin (q+1)) (ne : l ≠ j) : L (join (w.get (region x y)) (n+1)
      (tile w (n+1) (p+1) q x (y ∘ l.succAbove))) = 0 := by
    refine h.other w _ _ _ (face_cols _ _ l) ?_
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq ne.symm
    rw [←e,←hk]
    exact mem_region x (y ∘ l.succAbove) i k
  rw [tile_step,diff,rows,cols]
  have e' : (-1:ℝ)^(p+1+1) = (-1:ℝ)^p := by rw [pow_succ,pow_succ];ring
  simp only [map_add,map_smul,map_sum,smul_eq_mul,e']
  rw [sum_eq_single_of_mem i (mem_univ _) (fun l _ hl => by rw [E1 l hl,mul_zero]),
    sum_eq_single_of_mem j (mem_univ _) (fun l _ hl => by rw [E2 l hl,mul_zero]),←e]

theorem tile_bound {L : Box a b (n+1) →ₗ[ℝ] ℝ} (h : Probe L T) (w : Pick a b)
    (x : Fin p → Fin a) (y : Fin q → Fin b) (e : p + q = n + 2) :
    |L (tile w (n+1) p q x y)| ≤ count p q n * T := by
  induction n generalizing p q with
  | zero =>
    cases p with
    | zero => simp [tile,count]
    | succ p =>
      cases q with
      | zero => simp [tile,count]
      | succ q =>
        obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by omega
        rw [tile_start,count_nonempty]
        simpa using h.bound (fun _ => (x 0,y 0))
  | succ n ih =>
    cases p with
    | zero => simp [tile,count]
    | succ p =>
      cases q with
      | zero => simp [tile,count]
      | succ q =>
        obtain ⟨i,j,hij⟩ := w.exists_point x y
        rw [split_tile h w x y i j hij,pascal (by omega),add_mul]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact add_le_add (ih (h.coneAt _) _ _ (by omega)) (ih (h.coneAt _) _ _ (by omega))

end
end ProductVolume.Singular.Rectangle
