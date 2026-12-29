module

public import Proofs.Placed

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ}

def bridge (w : Pick a b) : (n : ℕ) → Field a b (Box a b (n+1))
  | 0 => 0
  | n+1 => fun p q x y => if p = 0 ∨ q = 0 then 0 else
      join (w.get (region x y)) (n+1)
        ((tile w (n+1) - placed (a:=a) (b:=b) (n+1) - diff (bridge w n)) p q x y)

theorem bridge_rows (w : Pick a b) (n q : ℕ) (x : Fin 0 → Fin a) (y : Fin q → Fin b) :
    bridge w n 0 q x y = 0 := by cases n <;> simp [bridge]

theorem bridge_cols (w : Pick a b) (n p : ℕ) (x : Fin p → Fin a) (y : Fin 0 → Fin b) :
    bridge w n p 0 x y = 0 := by cases n <;> simp [bridge]

theorem bridge_eq (w : Pick a b) (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b)
    (e : p + q = n + 2) :
    bd (Grid a b) (n+1) (bridge w (n+1) p q x y) =
      (tile w (n+1) - placed (a:=a) (b:=b) (n+1) - diff (bridge w n)) p q x y := by
  induction n generalizing p q with
  | zero =>
    cases p with
    | zero => cases q <;> simp [bridge_rows,placed,stair,tile,diff,rows,cols]
    | succ p =>
      cases q with
      | zero => cases p <;> simp [bridge_cols,placed,stair,tile,diff,rows,cols]
      | succ q =>
        obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by omega
        have E : placed 1 1 1 x y = basis (fun _ => (x 0,y 0) : Path a b 1) := by
          change embed x y 1 (stair 1 1 1) = _
          rw [stair,embed_basis]
        simp only [bridge,Pi.sub_apply,E]
        simp [diff,rows,cols]
        rw [tile_start];simp
  | succ n ih =>
    cases p with
    | zero => cases q <;> simp [bridge_rows,placed,stair,tile,diff,rows,cols]
    | succ p =>
      cases q with
      | zero => cases p <;> simp [bridge_cols,placed,stair,tile,diff,rows,cols]
      | succ q =>
        rw [bridge]
        dsimp only
        rw [ite_eq_right (by simp),join_bd]
        suffices h : bd (Grid a b) (n+1) ((tile w (n+2) - placed (a:=a) (b:=b) (n+2) -
            diff (bridge w (n+1))) (p+1) (q+1) x y) = 0 by rw [h,map_zero,sub_zero]
        simp only [Pi.sub_apply,map_sub]
        rw [bd_tile _ _ _ _ _ _ e,bd_placed _ _ _ _ _ e,diff_map]
        rw [diff_eq (g := tile w (n+1) - placed (a:=a) (b:=b) (n+1) - diff (bridge w n))
          (f := fun i j u v => bd (Grid a b) (n+1) (bridge w (n+1) i j u v)) _ _ (by
            intro i j he u v
            exact ih i j u v (by omega))]
        rw [diff_sub,diff_sub,diff_diff]
        simp

/-- Support is tested algebraically against all linear forms vanishing
on paths contained in the indicated region. -/
def Local (s : Finset (V a b)) (z : Box a b n) : Prop :=
  ∀ L : Box a b n →ₗ[ℝ] ℝ, (∀ u : Path a b n, (∀ i, u i ∈ s) → L (basis u) = 0) → L z = 0

theorem local_diff (f : Field a b (Box a b n))
    (hf : ∀ i j u v, Local (region u v) (f i j u v))
    (x : Fin p → Fin a) (y : Fin q → Fin b) :
    Local (region x y) (diff f p q x y) := by
  intro L h
  have E : L (rows f p q x y) = 0 := by
    cases p with
    | zero => simp [rows]
    | succ p =>
      rw [rows,map_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [map_smul,hf _ _ _ _ L (fun u hu => h u (fun k => face_rows x y i (hu k))),smul_zero]
  have E' : L (cols f p q x y) = 0 := by
    cases q with
    | zero => simp [cols]
    | succ q =>
      rw [cols,map_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [map_smul,hf _ _ _ _ L (fun u hu => h u (fun k => face_cols x y i (hu k))),smul_zero]
  rw [diff,map_add,E,map_smul,E',smul_zero,add_zero]

theorem Local.join_at {s : Finset (V a b)} {z : Box a b n} (h : Local s z)
    (v : V a b) (hv : v ∈ s) : Local s (join v n z) := by
  intro L hL
  refine h (L.comp (join v n)) ?_
  intro u hu
  rw [LinearMap.comp_apply,join_basis]
  refine hL _ ?_
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero];exact hv
  | succ i => rw [Fin.cons_succ];exact hu i

theorem local_tile (w : Pick a b) (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) :
    Local (region x y) (tile w n p q x y) := by
  induction n generalizing p q with
  | zero =>
    intro L hL
    simp only [tile,initial]
    split
    · exact hL _ (fun i => Fin.elim0 i)
    · exact map_zero _
  | succ n ih =>
    cases p with
    | zero => intro L _; simp [tile]
    | succ p =>
      cases q with
      | zero => intro L _; simp [tile]
      | succ q =>
        rw [tile_step]
        exact (local_diff _ ih x y).join_at _ (w.mem _ ⟨_,mem_region _ _ 0 0⟩)

theorem local_placed (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) :
    Local (region x y) (placed n p q x y) := by
  intro L hL
  cases n with
  | zero =>
    simp only [placed,initial]
    split
    · exact hL _ (fun i => Fin.elim0 i)
    · exact map_zero _
  | succ n =>
    have E : L.comp (embed x y (n+1)) = 0 := by
      refine lin_ext ?_
      intro u
      rw [LinearMap.comp_apply,embed_basis,LinearMap.zero_apply]
      exact hL _ (fun i => mem_region _ _ _ _)
    exact DFunLike.congr_fun E (stair p q (n+1))

theorem local_bridge (w : Pick a b) (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) :
    Local (region x y) (bridge w n p q x y) := by
  induction n generalizing p q with
  | zero => intro L _; exact map_zero _
  | succ n ih =>
    cases p with
    | zero => intro L _; rw [bridge_rows,map_zero]
    | succ p =>
      cases q with
      | zero => intro L _; rw [bridge_cols,map_zero]
      | succ q =>
        rw [bridge]
        dsimp only
        rw [ite_eq_right (by simp)]
        refine Local.join_at ?_ _ (w.mem _ ⟨_,mem_region _ _ 0 0⟩)
        intro L hL
        simp only [Pi.sub_apply,map_sub,local_tile w (n+1) _ _ x y L hL,
          local_placed (n+1) _ _ x y L hL,local_diff _ ih x y L hL,sub_zero]

end
end ProductVolume.Singular.Rectangle
