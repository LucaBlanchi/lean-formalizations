module

public import Proofs.Count

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ} {T s : ℝ}

/-- The chosen vertex order visits a specified simplex on one branch
of the recursion. All other branches remain unconstrained. -/
inductive Trace (w : Pick a b) : {p q n : ℕ} → (Fin (p+1) → Fin a) → (Fin (q+1) → Fin b) →
    Path (p+1) (q+1) (n+1) → ℝ → Prop
  | start (x : Fin 1 → Fin a) (y : Fin 1 → Fin b) :
      Trace w x y (fun _ => (0,0) : Path 1 1 1) 1
  | row {p q n : ℕ} {u : Path (p+1) (q+1) (n+1)} {s : ℝ}
      (x : Fin (p+2) → Fin a) (y : Fin (q+1) → Fin b) (j : Fin (q+1)) :
      (x 0,y j) = w.get (region x y) →
      Trace w (x ∘ Fin.succ) y u s → Trace w x y (newRow j u) s
  | col {p q n : ℕ} {u : Path (p+1) (q+1) (n+1)} {s : ℝ}
      (x : Fin (p+1) → Fin a) (y : Fin (q+2) → Fin b) (i : Fin (p+1)) :
      (x i,y 0) = w.get (region x y) →
      Trace w x (y ∘ Fin.succ) u s → Trace w x y (fresh i u) ((-1:ℝ)^p*s)

theorem Trace.size {w : Pick a b} {x : Fin (p+1) → Fin a} {y : Fin (q+1) → Fin b}
    {u : Path (p+1) (q+1) (n+1)} (t : Trace w x y u s) : n = p + q := by
  induction t <;> omega

theorem Trace.adjoin {w : Pick a b} {x : Fin (p+1) → Fin a} {y : Fin (q+1) → Fin b}
    {u : Path (p+1) (q+1) (n+1)} (t : Trace w x y u s) (z : V a b) (hz : z ∉ region x y) :
    Trace (w.first z) x y u s := by
  induction t with
  | start x y => exact .start x y
  | row x y j e _ ih =>
    refine .row _ _ j (by simp [Pick.first,hz,e]) (ih ?_)
    exact fun h => hz (by
      obtain ⟨i,k,rfl⟩ := mem_region_iff.mp h
      exact mem_region x y i.succ k)
  | col x y i e _ ih =>
    refine .col _ _ i (by simp [Pick.first,hz,e]) (ih ?_)
    exact fun h => hz (by
      obtain ⟨k,j,rfl⟩ := mem_region_iff.mp h
      exact mem_region x y k j.succ)

theorem install {u : Path (p+1) (q+1) (n+1)} (t : Cell u s)
    (x : Fin (p+1) → Fin a) (y : Fin (q+1) → Fin b)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ w, Trace w x y u s := by
  induction t with
  | start => exact ⟨Pick.any (x 0,y 0),.start x y⟩
  | row j _ ih =>
    obtain ⟨w,hw⟩ := ih (x ∘ Fin.succ) y (hx.comp (Fin.succ_injective _)) hy
    refine ⟨w.first (x 0,y j), .row x y j (by simp [Pick.first,mem_region]) (hw.adjoin _ ?_)⟩
    intro h
    obtain ⟨i,k,he⟩ := mem_region_iff.mp h
    exact Fin.succ_ne_zero i (hx (congrArg Prod.fst he))
  | col i _ ih =>
    obtain ⟨w,hw⟩ := ih x (y ∘ Fin.succ) hx (hy.comp (Fin.succ_injective _))
    refine ⟨w.first (x i,y 0), .col x y i (by simp [Pick.first,mem_region]) (hw.adjoin _ ?_)⟩
    intro h
    obtain ⟨k,j,he⟩ := mem_region_iff.mp h
    exact Fin.succ_ne_zero j (hy (congrArg Prod.snd he))

def place (x : Fin p → Fin a) (y : Fin q → Fin b) (u : Path p q n) : Path a b n :=
  fun i => (x (u i).1,y (u i).2)

theorem place_row (x : Fin (p+1) → Fin a) (y : Fin q → Fin b) (j : Fin q)
    (u : Path p q n) :
    place x y (newRow j u) =
      (Fin.cons (x 0,y j) (place (x ∘ Fin.succ) y u) : Path a b (n+1)) := by
  funext k
  cases k using Fin.cases <;> simp [place,newRow]

theorem place_col (x : Fin p → Fin a) (y : Fin (q+1) → Fin b) (i : Fin p)
    (u : Path p q n) :
    place x y (fresh i u) =
      (Fin.cons (x i,y 0) (place x (y ∘ Fin.succ) u) : Path a b (n+1)) := by
  funext k
  cases k using Fin.cases <;> simp [place]

theorem Trace.restBound {w : Pick a b} {x : Fin (p+1) → Fin a} {y : Fin (q+1) → Fin b}
    {u : Path (p+1) (q+1) (n+1)} (t : Trace w x y u s)
    {L : Box a b (n+1) →ₗ[ℝ] ℝ} (h : Probe L T) :
    |L (tile w (n+1) (p+1) (q+1) x y) - s * L (basis (place x y u))| ≤
      (count (p+1) (q+1) n - 1) * T := by
  induction t with
  | start x y =>
    rw [tile_start]
    simp; exact sub_self _
  | @row p q n u s x y j hxy e ih =>
    have en := e.size
    have H := ih (h.coneAt (x 0,y j))
    have R := tile_bound (h.coneAt (x 0,y j)) w x (y ∘ j.succAbove) (by omega)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,join_basis] at H
    rw [LinearMap.comp_apply] at R
    rw [split_tile h w x y 0 j hxy,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
      place_row,pascal (by omega),add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (add_le_add H R).trans (by ring_nf;exact le_rfl)
  | @col p q n u s x y i hxy e ih =>
    have en := e.size
    have H := ih (h.coneAt (x i,y 0))
    have R := tile_bound (h.coneAt (x i,y 0)) w (x ∘ i.succAbove) y (by omega)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,join_basis] at H
    rw [LinearMap.comp_apply] at R
    rw [split_tile h w x y i 0 hxy,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
      place_col,pascal (by omega),add_sub_assoc,mul_assoc ((-1:ℝ)^p) s,←mul_sub]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (add_le_add R H).trans (by ring_nf;exact le_rfl)

/-- Every signed pulling simplex can be forced into the shuffle estimate
at a cost of exactly one of its binomially many terms. -/
theorem oneCell {u : Path (p+1) (q+1) (n+1)} (t : Cell u s)
    {F : Path (p+1) (q+1) (n+1) → ℝ} (h : Relative F T)
    (ha : Probe (lin F) T) :
    lin F (stair (p+1) (q+1) (n+1)) - ((n.choose p : ℝ) - 1) * T ≤ s * F u := by
  obtain ⟨w,hw⟩ := install t id id Function.injective_id Function.injective_id
  have H := hw.restBound ha
  rw [coincide w h t.size,count_nonempty,lin_basis] at H
  have he : place id id u = u := by funext i; simp [place]
  rw [he] at H
  exact sub_le_comm.mp (le_trans (le_abs_self _) H)

end
end ProductVolume.Singular.Rectangle
