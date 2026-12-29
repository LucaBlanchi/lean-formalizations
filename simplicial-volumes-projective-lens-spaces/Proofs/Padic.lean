module

public import Proofs.Projective
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
namespace CyclicBar

noncomputable section

def residue4 : ℤ_[2] →+* R := PadicInt.toZModPow 2

def mass {G : Type*} (z : Formal ℤ_[2] G) := (z.map (fun v => ‖v.1‖)).sum

theorem norm_odd (p : ℤ_[2]) (hp : odd (residue4 p)) : ‖p‖ = 1 := by
  apply (PadicInt.norm_le_one p).eq_of_not_lt
  intro h
  obtain ⟨q,hq⟩ := (PadicInt.norm_lt_one_iff_dvd p).mp h
  have e : red (residue4 p) = 0 := by
    rw [hq,map_mul,map_mul,map_natCast,map_natCast,show (↑(2:ℕ) : F) = 0 by decide,zero_mul]
  rcases hp with v|v <;> rw [v] at e <;> revert e <;> decide

theorem norm_two (p : ℤ_[2]) (hp : residue4 p = 2) : 1 ≤ 2*‖p‖ := by
  by_cases h : ‖p‖ < 1
  · obtain ⟨q,hq⟩ := (PadicInt.norm_lt_one_iff_dvd p).mp h
    have e : ‖q‖ = 1 := by
      apply (PadicInt.norm_le_one q).eq_of_not_lt
      intro j
      obtain ⟨r,hr⟩ := (PadicInt.norm_lt_one_iff_dvd q).mp j
      rw [hq,hr,map_mul,map_mul,map_natCast,←mul_assoc,
        show (↑(2:ℕ):R) * ↑(2:ℕ) = 0 by decide,zero_mul] at hp
      revert hp; decide
    rw [hq,norm_mul,PadicInt.norm_p,e]; norm_num
  · linarith

theorem singleton (p : ℤ_[2]) {G : Type*} (w : Word G) :
    (cost [(residue4 p,w)] : ℝ) ≤ 2*‖p‖ := by

  rcases cases4 (residue4 p) with e|e|e|e
  · rw [e]; change (↑(0:ℕ) : ℝ) ≤ _; simp
  · rw [e,norm_odd p (.inl e)]; change (↑(2:ℕ) : ℝ) ≤ _; norm_num
  · rw [e]; change (↑(1:ℕ) : ℝ) ≤ _; simpa using norm_two p e
  · rw [e,norm_odd p (.inr e)]; change (↑(2:ℕ) : ℝ) ≤ _; norm_num

theorem mass_cost {G : Type*} (z : Formal ℤ_[2] G) :
    (cost (read4 residue4 z) : ℝ) ≤ 2 * mass z := by
  induction z with
  | nil => simp [read4,cost,mass,units,twos]
  | cons v z ih =>
    obtain ⟨p,w⟩ := v
    unfold read4 mass at ih ⊢
    rw [List.map_cons,cost_cons,Nat.cast_add,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (singleton p w) ih

theorem padic_lens {m : ℕ} [NeZero m] (hm : 8 ∣ m) (k : ℕ) (z : Formal ℤ_[2] (ZMod m))
    (u : Degree z (2*(k+1)+1)) (h : Closed z) (v : detected residue4 (k+1) z) :
    2^(k+2) ≤ mass z := by
  have b := cost_bound hm k _ (read_uniform residue4 u) (read_cycle _ h) v
  have d : (8:ℝ)*2^k ≤ 2*mass z := calc
    _ = ↑(8*2^k : ℕ) := by push_cast; rfl
    _ ≤ _ := le_trans (Nat.cast_le.mpr b) (mass_cost z)
  rw [pow_add]
  linarith

theorem padic_projective (k : ℕ) :
    (∃ z : Formal ℤ_[2] F, Degree z (2*k+1) ∧ Closed z ∧ detected residue4 k z ∧
       mass z = 2^k) ∧
    ∀ z : Formal ℤ_[2] F, Degree z (2*k+1) → Closed z → detected residue4 k z →
      2^k ≤ mass z := by
  refine ⟨⟨standardChain ℤ_[2] k,std_degree k,std_closed k,std_detect _ _,?_⟩,?_⟩
  · simp [mass,standardChain,Function.comp_def,standard_length]
  · intro z u h d
    have e := odd_coarse (by decide : 2 ∣ 2) k _ (red_uniform (read_uniform residue4 u))
      (red_cycle (read_cycle _ h)) d
    simp only [reduction,List.length_map] at e
    have j : 2*2^k ≤ cost (read4 residue4 z) := by unfold cost; omega
    have q := (Nat.cast_le (α:=ℝ)).mpr j
    push_cast at q
    linarith [mass_cost z]

end

end CyclicBar
