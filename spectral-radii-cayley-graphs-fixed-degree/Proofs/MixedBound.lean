module
public import Proofs.Mixed
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

abbrev Route (P : Fin m → Block d b) := Word (fun i => (P i).G)
abbrev Potentials (P : Fin m → Block d b) := (i : Fin m) → (P i).G → ℝ
def productWeight (H : Potentials P) (p : Route P) :=
  (p.toList.map (fun x => H x.1 x.2⁻¹)).prod

theorem productWeight_pos {H : Potentials P} (hp : ∀ i g, 0 < H i g) (p : Route P) :
    0 < productWeight H p := by
  apply List.prod_pos
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact hp _ _

theorem productWeight_pair {H : Potentials P} (h1 : ∀ i, H i 1 = 1) {i : Fin m}
    (p : Word.Pair (fun j => (P j).G) i) :
    productWeight H (Word.rcons p) = H i p.head⁻¹ * productWeight H p.tail := by
  unfold Word.rcons
  split
  · rename_i e; simp [e,h1]
  · rfl

theorem productWeight_head {H : Potentials P} (h1 : ∀ i, H i 1 = 1) (i : Fin m) (p : Route P) :
    productWeight H p = H i (Word.equivPair i p).head⁻¹ * productWeight H (Word.equivPair i p).tail := by
  simpa only [← Word.equivPair_symm,Equiv.symm_apply_apply] using
    productWeight_pair h1 (Word.equivPair i p)

theorem productWeight_step {H : Potentials P} (h1 : ∀ i, H i 1 = 1) {w : ℝ} (i : Fin m)
    (hh : ∀ g, adj (P i).S (H i) g = (w⁻¹ + (P i).cost w) * H i g - w⁻¹ * mass g)
    (z : Route P) :
    (∑ a, productWeight H (inc P i ((P i).S a)⁻¹ • z)) =
      (w⁻¹ + (P i).cost w) * productWeight H z -
      w⁻¹ * mass ((Word.equivPair i z).head)⁻¹ * productWeight H (Word.equivPair i z).tail := by
  rw [productWeight_head h1 i z]
  let p := Word.equivPair i z
  have aux (a : (P i).I) : productWeight H (inc P i ((P i).S a)⁻¹ • z) =
      H i (p.head⁻¹ * (P i).S a) * productWeight H p.tail := by
    unfold inc
    rw [Word.of_smul_def,productWeight_pair h1]
    simp [p]
  simp_rw [aux]
  rw [← Finset.sum_mul]
  change adj (P i).S (H i) p.head⁻¹ * _ = _
  rw [hh]
  dsimp only [p]
  ring

theorem mixed_upper [NeZero m] (P : Fin m → Block d b) {w : ℝ} (hw : w ∈ Window d)
    (hpw : 0 < w) :
    Super (marked P) (w⁻¹ + ∑ i, (P i).cost w) := by
  choose H h1 hp _ hf using (fun i => (P i).responds w hw)
  let f : Mixed P → ℝ := fun x => productWeight (P := P) H (x⁻¹ • (Word.empty : Route P))
  refine ⟨f,fun x => productWeight_pos hp _,?_⟩
  intro x
  let z := x⁻¹ • (Word.empty : Route P)
  let k := z.fstIdx.getD 0
  have hs (i : Fin m) : (∑ a, f (x * marked P ⟨i,a⟩)) ≤
      (P i).cost w * f x + (if k = i then w⁻¹ * f x else 0) := by
    have e (a : (P i).I) : f (x * marked P ⟨i,a⟩) =
        productWeight H (inc P i ((P i).S a)⁻¹ • z) := by
      simp only [f,z,marked,mul_inv_rev,map_inv,mul_smul]
    simp_rw [e]
    rw [productWeight_step h1 i (hf i)]
    change _ ≤ (P i).cost w * productWeight H z + (if k = i then w⁻¹ * productWeight H z else 0)
    split
    · have hnn : 0 ≤ mass (Word.equivPair i z).head⁻¹ := nn (P i).S 0 _
      exact (sub_le_self _ (mul_nonneg (mul_nonneg (by positivity) hnn)
        (productWeight_pos hp _).le)).trans_eq (by ring)
    · rename_i hn
      have hw' : z.fstIdx ≠ some i := fun e => hn (by simp [k,e])
      rw [Word.equivPair_eq_of_fstIdx_ne hw']
      change _ - w⁻¹ * mass (1:(P i).G)⁻¹ * productWeight H z ≤ _
      simp [mass,add_mul]
  rw [adj,Fintype.sum_sigma]
  refine le_trans (Finset.sum_le_sum (fun i _ => hs i)) (le_of_eq ?_)
  rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,← Finset.sum_mul,add_mul,add_comm]

end
end SpectralRadii.Walk
