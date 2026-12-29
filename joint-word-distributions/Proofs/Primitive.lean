module
public import Proofs.Cosets

@[expose] public section
noncomputable section
namespace WordTests
open Finset Function
open scoped Classical
variable {G : Type} [Group G] [Finite G] {r : ℕ}

variable [Fintype (Normal G)]

def part (N : Normal G) (x : Fin r → G) := weight (fun M => mass M x) N

omit [Finite G] in
theorem decompose (N : Normal G) (x : Fin r → G) :
    ∑ M ∈ over N, part M x = mass N x := weights (fun M => mass M x) N

theorem shift_part (N M : Normal G) (x : Fin r → G) :
    avg (fun y => part N (x * embed r M y)) = if M ≤ N then part N x else 0 := by
  apply invert (f := fun K => avg (fun y => part K (x * embed r M y)))
    (g := fun K => if M ≤ K then part K x else 0) _ N
  intro K
  rw [← avg_sum_comm _ (fun y L => part L (x * embed r M y))]
  simp only [decompose,shift_mass,← sum_filter]
  rw [← decompose]
  congr 1
  ext i
  simp [sup_le_iff,and_comm]

theorem invariant (N : Normal G) (x y : Fin r → G) (h : lower r N x = lower r N y) :
    part N x = part N y := by
  obtain ⟨z,rfl⟩ := (lower_eq _ _ _).mp h
  have e (w : Fin r → G) : part N w = avg (fun t => part N (w * embed r N t)) :=
    by simpa using (shift_part N N w).symm
  rw [e x,e (x * _)]
  simp only [mul_assoc,← map_mul]
  exact (left z (fun t => part N (x * embed r N t))).symm

theorem part_visible (N : Normal G) (x : Fin r → G) (hne : part N x ≠ 0) :
    Visible r (Factor N) := by
  choose s hs using lift_onto (down_onto N) r
  let f : (Fin r → Factor N) → ℝ := fun y => part N (x * s y)
  have he (y) : f (lower r N y) = part N (x * y) := by
    apply invariant
    rw [map_mul,map_mul]
    exact congrArg _ (hs _)
  refine ⟨f,by simpa using (show f (lower r N 1) ≠ 0 from by rw [he,mul_one]; exact hne),?_⟩
  intro A hA hn w
  let K : Normal (Factor N) := ⟨A,hA⟩
  let M := pre (down N) K
  have bad : ¬ M ≤ N := by
    intro h
    apply hn
    apply bot_unique
    intro y hy
    obtain ⟨a,rfl⟩ := down_onto N y
    exact (down_one N a).mpr ((show M.val ≤ N.val from h) (show a ∈ M.val from hy))
  let p : M.val →* A := (down N |>.comp M.val.subtype).codRestrict A (fun x => x.property)
  have hp : Surjective p := by
    rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := down_onto N y
    exact ⟨⟨a,hy⟩,rfl⟩
  obtain ⟨v,rfl⟩ := lift_onto (down_onto N) r w
  rw [← uniform _ (lift_onto hp r)]
  refine Eq.trans (avg_congr ?_) ((shift_part N M (x*v)).trans (ite_eq_right bad))
  intro t
  change f (lower r N v * lower r N (embed r M t)) = _
  rw [← map_mul,he,mul_assoc]

end WordTests
