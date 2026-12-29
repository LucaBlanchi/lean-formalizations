module

public import Proofs.LiftChoice

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Lift

def root (s : Lift n m) : Body m → ℂ :=
  (sqrt_ratio (pick_down s.down).symm).choose

theorem root_prop (s : Lift n m) : Continuous s.root ∧ (∀ t, s.root t ≠ 0) ∧
    ∀ t, s.v t = s.root t ^ 2 • (pick s.down).v t :=
  (sqrt_ratio (pick_down s.down).symm).choose_spec

def base (s : Lift n 1) : ℂ :=
  (sqrt_num (s.coord finish / s.coord start) (div_ne_zero (s.coord_ne _) (s.coord_ne _))).choose

theorem base_sq (s : Lift n 1) : s.base ^ 2 = s.coord finish / s.coord start :=
  (sqrt_num _ (div_ne_zero (s.coord_ne finish) (s.coord_ne start))).choose_spec

/-- A square root of the relative phase on each edge. The choice on the
reference lift is arbitrary but must be made once for each projected edge. -/
def phase (s : Lift n 1) : ℂ := s.root finish / s.root start * (pick s.down).base

theorem phase_sq (s : Lift n 1) : s.phase ^ 2 = s.coord finish / s.coord start := by
  have hc t := coord_scale _ _ _ _ _ (s.root_prop.2.2 t)
  rw [phase, mul_pow, base_sq, div_pow, hc finish, hc start, mul_div_mul_comm]

theorem phase_ne (s : Lift n 1) : s.phase ≠ 0 := by
  intro h
  have he := s.phase_sq
  rw [h, zero_pow (by decide : 2 ≠ (0:ℕ))] at he
  exact div_ne_zero (s.coord_ne _) (s.coord_ne _) he.symm

theorem phase_change (s w : Lift n 1) (r : Body 1 → ℂ) (hr : Continuous r)
    (hn : ∀ t, r t ≠ 0) (he : ∀ t, s.v t = r t ^ 2 • w.v t) :
    s.phase = r finish / r start * w.phase := by
  have hd : s.down = w.down := down_eq.mpr fun t => by
    rw [he, proj_scale (pow_ne_zero _ (hn t))]
  have hf (t) : s.root t ^ 2 = (r t * w.root t) ^ 2 := by
    apply smul_left_injective ℂ ((pick w.down).nz t)
    have h := s.root_prop.2.2 t
    rw [hd, he, w.root_prop.2.2, smul_smul, ← mul_pow] at h
    exact h.symm
  have h := square_unique s.root_prop.1 (hr.mul w.root_prop.1) s.root_prop.2.1 hf
  unfold phase
  rw [h,hd]
  simp only [Pi.mul_apply, mul_div_mul_comm, mul_assoc]

theorem phase_neg (s w : Lift n 1) (h : ∀ t, s.v t = -w.v t) : s.phase = w.phase := by
  rw [phase_change s w (fun _ => Complex.I) continuous_const (fun _ => Complex.I_ne_zero)
    (fun t => by rw [h]; simp), div_self Complex.I_ne_zero, one_mul]

def edge (s : Lift n m) (i j : Fin (m+1)) : Lift n 1 :=
  s.restrict (fun l : Fin 2 => if l = 0 then i else j)

theorem edge_point0 (s : Lift n m) (i j : Fin (m+1)) :
    (s.edge i j).v start = s.v (StdSimplex.single i) := by
  simp [edge,restrict,start]

theorem edge_point1 (s : Lift n m) (i j : Fin (m+1)) :
    (s.edge i j).v finish = s.v (StdSimplex.single j) := by
  simp [edge,restrict,finish]

theorem edge_phase_sq (s : Lift n m) (i j : Fin (m+1)) :
    (s.edge i j).phase ^ 2 = s.coord (StdSimplex.single j) / s.coord (StdSimplex.single i) := by
  rw [phase_sq]
  simp [coord,point,ray,edge_point0,edge_point1]

theorem edge_change (s w : Lift n m) (r : Body m → ℂ) (hr : Continuous r)
    (hn : ∀ t, r t ≠ 0) (he : ∀ t, s.v t = r t ^ 2 • w.v t) (i j : Fin (m+1)) :
    (s.edge i j).phase = r (StdSimplex.single j) / r (StdSimplex.single i) *
      (w.edge i j).phase := by
  let f := fun l : Fin 2 => if l = 0 then i else j
  have hh := phase_change (s.edge i j) (w.edge i j) (r ∘ StdSimplex.map f)
    (hr.comp (StdSimplex.continuous_map _ _)) (fun _ => hn _) (fun _ => he _)
  simpa [start,finish,f] using hh

end Lift

end
end CapVolume.Projective
