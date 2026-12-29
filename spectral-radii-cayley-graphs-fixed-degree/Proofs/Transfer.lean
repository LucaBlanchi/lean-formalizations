module
public import Proofs.CutWeight
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

/-- Scalar path equation in weak form. -/
def PathMode (n : ℕ) (c l : ℝ) (v : Pos n → ℝ) :=
  (∀ i, 0 < v i) ∧ ∀ z : Pos n → ℝ,
    (∑ i : Fin n, v i.castSucc * z i.succ) + (∑ i : Fin n, v i.succ * z i.castSucc) +
      c*(v 0*z 0 + v (Fin.last n)*z (Fin.last n)) = l * ∑ i, v i*z i

def packet (S : I → G) (f : G → ℝ) (v : Pos n → ℝ) (x : State n I G) :=
  ∑ j, v j * part S f x j

def ends (S : I → G) (f : G → ℝ) (v : Pos n → ℝ) (x : State n I G) :=
  v 0 * rest S f x 0 + v (Fin.last n) * rest S f x (Fin.last n)

variable {v : Pos n → ℝ} {c l : ℝ} (f : G → ℝ) (x : State n I G)

omit [AddCommGroup I] in
theorem shifted_sum (h : Mark S) (hn : 0 < n) :
    (∑ t : Bool, packet S f v (push S t x)) =
      (∑ i : Fin n, v i.castSucc * part S f x i.succ) +
      (∑ i : Fin n, v i.succ * part S f x i.castSucc) + f ((x 0).1 * S (x 0).2) * ends S f v x := by
  rw [Fintype.sum_bool]
  change packet S f v (next S x) + packet S f v (prev S x) = _
  rw [packet,packet,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => v j * part S f (prev S x) j)]
  simp_rw [next_part f x h.square,next_last,prev_first f x hn,prev_part f x h.square]
  unfold ends dual
  ring

variable [Fintype I]

omit [Fintype I] in
theorem state_move (h : Mark S) (g : Shift n h) (a : Choices I) :
    state h (g*shiftMark n h a) = action S a (state h g) := by
  rw [state,Subgroup.coe_mul,mul_inv_rev,Equiv.Perm.mul_apply];rfl

theorem transfer (h : Mark S) (hn : 0 < n) (hv : PathMode n c l v)
    (g : Shift n h) :
    adj (shiftMark n h) (packet S f v ∘ state h) g =
      (Fintype.card I : ℝ)^2*l*packet S f v (state h g) +
        Fintype.card I * (adj S f (state h g 0).1 - (Fintype.card I*c)*f (state h g 0).1) *
          ends S f v (state h g) := by
  let z := state h g
  let D : ℝ := Fintype.card I
  have hc (t : Bool) (a b : I) :
      packet S f v (action S (t,a,b) z) = packet S f v (push S t (change a z)) := by
    simp only [action,packet,part_change]
  have block (a : I) :
      (∑ t : Bool, packet S f v (push S t (change a z))) =
        (∑ i : Fin n, v i.castSucc * part S f z i.succ) +
        (∑ i : Fin n, v i.succ * part S f z i.castSucc) +
        f ((z 0).1 * S ((z 0).2+a)) * ends S f v z := by
    rw [shifted_sum _ _ h hn]
    simp only [part_change,ends,rest_change]
    simp [change]
  have eq : (∑ a, f ((z 0).1 * S ((z 0).2+a))) = adj S f (z 0).1 :=
    Equiv.sum_comp (Equiv.addLeft (z 0).2) (fun i => f ((z 0).1 * S i))
  have ee : v 0*part S f z 0 + v (Fin.last n)*part S f z (Fin.last n) =
      f (z 0).1 * ends S f v z := by
    rw [split_part,split_part,ends];ring
  have mode := hv.2 (part S f z)
  rw [ee] at mode
  change _ + _ + _ = l * packet S f v z at mode
  simp only [adj,comp_apply,state_move,Fintype.sum_prod_type]
  change (∑ t : Bool, ∑ a : I, ∑ b : I, packet S f v (action S (t,a,b) z)) =
    D^2*l*packet S f v z + D*(adj S f (z 0).1 - D*c*f (z 0).1)*ends S f v z
  simp only [hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [block]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul,eq]
  unfold D
  linear_combination (Fintype.card I : ℝ)^2 * mode

end Rotor
end
end SpectralRadii.Walk
