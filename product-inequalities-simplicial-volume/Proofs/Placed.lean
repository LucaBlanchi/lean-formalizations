module

public import Proofs.Tile

@[expose] public section
open Finset
namespace ProductVolume.Singular.Rectangle
noncomputable section
open Chain

variable {a b p q n : ℕ}

def embed (x : Fin p → Fin a) (y : Fin q → Fin b) (n : ℕ) : Box p q n →ₗ[ℝ] Box a b n :=
  Chain.bind (fun u => basis (fun i => (x (u i).1,y (u i).2) : Path a b n))

theorem embed_basis (x : Fin p → Fin a) (y : Fin q → Fin b) (u : Path p q n) :
    embed x y n (basis u) = basis (fun i => (x (u i).1,y (u i).2) : Path a b n) := bind_basis _ _

theorem embed_bd (x : Fin p → Fin a) (y : Fin q → Fin b) (z : Box p q (n+1)) :
    bd (Grid a b) n (embed x y (n+1) z) = embed x y n (bd (Grid p q) n z) := by
  have E : (bd (Grid a b) n).comp (embed x y (n+1)) =
      (embed x y n).comp (bd (Grid p q) n) := by
    refine lin_ext ?_
    intro u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,embed_basis,bd_basis,bd_basis,map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul,embed_basis];rfl
  exact DFunLike.congr_fun E z

theorem embed_dx (x : Fin (p+1) → Fin a) (y : Fin q → Fin b) (i : Fin (p+1))
    (z : Box p q n) : embed x y n (dX i q n z) = embed (x ∘ i.succAbove) y n z := by
  have E : (embed x y n).comp (dX i q n) = embed (x ∘ i.succAbove) y n := by
    refine lin_ext ?_
    intro u
    rw [LinearMap.comp_apply,dX_basis,embed_basis,embed_basis];rfl
  exact DFunLike.congr_fun E z

theorem embed_dy (x : Fin p → Fin a) (y : Fin (q+1) → Fin b) (i : Fin (q+1))
    (z : Box p q n) : embed x y n (dY i p n z) = embed x (y ∘ i.succAbove) n z := by
  have E : (embed x y n).comp (dY i p n) = embed x (y ∘ i.succAbove) n := by
    refine lin_ext ?_
    intro u
    rw [LinearMap.comp_apply,dY_basis,embed_basis,embed_basis];rfl
  exact DFunLike.congr_fun E z

def placed : (n : ℕ) → Field a b (Box a b n)
  | 0 => initial a b
  | n+1 => fun p q x y => embed x y (n+1) (stair p q (n+1))

theorem placed_id (p q n : ℕ) :
    placed (n+1) p q id id = stair p q (n+1) := by
  have E : embed (id : Fin p → _) (id : Fin q → _) (n+1) = LinearMap.id := by
    apply lin_ext;intro u;rw [embed_basis];rfl
  rw [placed]; dsimp only;rw [E];rfl

theorem bd_placed (n p q : ℕ) (x : Fin p → Fin a) (y : Fin q → Fin b) (e : p + q = n + 2) :
    bd (Grid a b) n (placed (n+1) p q x y) = diff (placed n) p q x y := by
  cases n with
  | zero =>
    change _ = diff (initial a b) p q x y
    cases p with
    | zero =>
      have : q = 2 := by omega
      subst q
      rw [initial_empty];simp [placed,stair]
    | succ p =>
      cases q with
      | zero =>
        have : p = 1 := by omega
        subst p
        simp [placed,stair,diff,rows,cols,initial]
      | succ q =>
        obtain ⟨rfl,rfl⟩ : p = 0 ∧ q = 0 := by omega
        rw [placed];dsimp only;rw [stair,embed_basis,initial_boundary]
  | succ n =>
    cases p with
    | zero => cases q <;> simp [placed,diff,rows,cols,stair]
    | succ p =>
      cases q with
      | zero => cases p <;> simp [placed,diff,rows,cols,stair]
      | succ q =>
        rw [placed,embed_bd,bd_stair p q _ (by omega) (by omega),DX_apply,DY_apply,diff,rows,cols]
        have e' : (-1:ℝ)^(p+1+1) = (-1:ℝ)^p := by rw [pow_succ,pow_succ];ring
        simp only [map_add,map_smul,map_sum,embed_dx,embed_dy,e',placed]

end
end ProductVolume.Singular.Rectangle
