module

public import Proofs.Cone

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {K : Family} {k m n : ℕ}

def natural (K : Family) (w : C (Model n) m) : C K n →ₗ[ℝ] C K m :=
  Chain.bind (fun x => push (K := K) x m w)

theorem natural_basis (w : C (Model n) m) (x : K.obj n) :
    natural K w (basis x) = push (K := K) x m w := bind_basis _ _

theorem push_natural (x : K.obj k) (w : C (Model n) m) (z : C (Model k) n) :
    push (K := K) x m (natural (Model k) w z) =
    natural K w (push (K := K) x n z) := by
  have h : (push (K := K) x m).comp (natural (Model k) w) =
      (natural K w).comp (push (K := K) x n) := by
    refine lin_ext ?_
    intro g
    rw [LinearMap.comp_apply,LinearMap.comp_apply,natural_basis,push_basis,natural_basis]
    exact push_push x g w
  exact DFunLike.congr_fun h z

def top (n : ℕ) : C (Model n) n := basis (id : Fin n → Fin n)

theorem push_top (x : K.obj n) : push (K := K) x n (top n) = basis x := by
  rw [top,push_basis,K.identity]

theorem push_alt_top (x : K.obj n) :
    push (K := K) x n (alt (Model n) n (top n)) = alt K n (basis x) := by
  rw [top,alt_basis,alt_basis,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul,push_basis]
  rfl

/-- The universal prism between alternation and the identity. -/
def prism : (n : ℕ) → C (Model n) (n+1)
  | 0 => 0
  | n+1 => cone 0 (n+1) (alt (Model (n+1)) (n+1) (top (n+1)) - top (n+1) -
      natural (Model (n+1)) (prism n) (bd (Model (n+1)) n (top (n+1))))

def H (K : Family) (n : ℕ) := natural K (prism n)

theorem H_zero (x : C K 0) : H K 0 x = 0 := by
  have h : H K 0 = 0 := by
    refine lin_ext ?_
    intro a
    rw [H,natural_basis,prism,map_zero]
    rfl
  rw [h]; rfl

theorem transfer (n : ℕ) {K : Family} (z : C K (n+1))
    (close : ∀ x : C (Model (n+1)) (n+1),
      bd (Model (n+1)) n (alt (Model (n+1)) (n+1) x - x -
        H (Model (n+1)) n (bd (Model (n+1)) n x)) = 0) :
    bd K (n+1) (H K (n+1) z) = alt K (n+1) z - z - H K n (bd K n z) := by
  have h : (bd K (n+1)).comp (H K (n+1)) =
      alt K (n+1) - LinearMap.id - (H K n).comp (bd K n) := by
    refine lin_ext ?_
    intro y
    rw [LinearMap.comp_apply, H, natural_basis,push_bd,prism,cone_bd]
    unfold H at close
    rw [close, map_zero,sub_zero,map_sub,map_sub,push_alt_top,push_top,push_natural,
      ← push_bd,push_top]
    rfl
  exact DFunLike.congr_fun h z

theorem close_model (n : ℕ) (x : C (Model (n+1)) (n+1)) :
    bd (Model (n+1)) n (alt (Model (n+1)) (n+1) x - x -
        H (Model (n+1)) n (bd (Model (n+1)) n x)) = 0 := by
  rw [map_sub,map_sub,bd_alt]
  cases n with
  | zero => rw [alt_zero,H_zero,map_zero,sub_self,sub_self]
  | succ k =>
    rw [transfer k _ (close_model k),bd_bd,map_zero,sub_zero,sub_self]
termination_by n

theorem homotopy (n : ℕ) {K : Family} (z : C K (n+1)) :
    bd K (n+1) (H K (n+1) z) = alt K (n+1) z - z - H K n (bd K n z) := by
  exact transfer n z (close_model n)

theorem alt_cycles (h : Co K (n+1)) (hc : Closed h) (z : C K (n+1))
    (hz : bd K n z = 0) : h (alt K (n+1) z) = h z := by
  have e := hc (H K (n+1) z)
  rwa [homotopy,hz,map_zero,sub_zero,map_sub,sub_eq_zero] at e

end
end ProductVolume.Singular
