module

public import Matrices.Successive
public import Matrices.FrameCovolume
public import Matrices.ReducedExistence

@[expose] public section


namespace Matrices
open Submodule Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem minima_product {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (hs : span ℝ (L : Set E) = ⊤) (hd : finrank ℝ E = n) :
    ZLattice.covolume L / ((2:ℝ)^n)^n ≤ ∏ i : Fin n, successive L i.val ∧
    (∏ i : Fin n, successive L i.val) ≤
      ((n:ℝ)*2^n*2^n)^n * ZLattice.covolume L := by
  obtain ⟨v,w,u,h,hv,hL⟩ := exists_reduced_frame L hs hd
  have hm := h.minima hv
  rw [hL] at hm
  rw [h.covolume_eq hv hd hL]
  constructor
  · have hh := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => show 0 ≤ ‖w i‖ / (2:ℝ)^n by positivity)
      (fun i _ => (hm i).1)
    simpa only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hh
  · have hh := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => le_trans (by positivity) (hm i).1) (fun i _ => (hm i).2)
    simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hh
end Matrices
