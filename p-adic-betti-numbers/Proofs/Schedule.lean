module

public import Proofs.CRT

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ}

theorem lift_steps [Fact p.Prime] {A : ℕ → ℕ} (hA : StrictMono A)
    (u : ℕ → ℕ) (h : ∀ i, u (i+1) ≡ u i [MOD p^A i]) :
    ∃ x : ℤ_[p], ∀ i, PadicInt.toZModPow (A i) x = (u i : ZMod (p^A i)) := by
  let f (i : ℕ) : ℤ := u i
  have hd (i : ℕ) : (p : ℤ)^i ∣ f (i+1) - f i := by
    rw [← Nat.cast_pow]
    exact Nat.modEq_iff_dvd.mp ((h i).symm.of_dvd (pow_dvd_pow p (hA.id_le i)))
  have ht (i j : ℕ) (hj : i ≤ j) : u j ≡ u i [MOD p^A i] := by
    induction j,hj using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih => exact ((h j).of_dvd (pow_dvd_pow p (hA.monotone hij))).trans ih
  refine ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p hd), fun i => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hd]
  simp only [f, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
  exact ht _ _ (hA.id_le i)

structure Stage (p : ℕ) where
  a : ℕ
  u : ℕ
  v : ℕ
  pos : 0 < a
  u_unit : ¬ p ∣ u
  v_unit : ¬ p ∣ v

def Transition (i : ℕ) (L : Finset ℕ) (x y : Stage p) : Prop :=
  (i+2)*(x.a + 1) < y.a ∧ x.a < y.a ∧
  y.u ≡ x.u [MOD p^x.a] ∧ y.v ≡ x.v [MOD p^x.a] ∧
  0 < y.u ∧ y.u < p^y.a ∧ 0 < y.v ∧ y.v < p^y.a ∧
  ∀ q : ℕ, q.Prime → (q ∣ p^y.a-y.u ∧ q ∣ p^y.a-y.v ↔ q ∈ L)

theorem transition_exists (hp : p.Prime) (x : Stage p) (i : ℕ) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ p) : ∃ y : Stage p, Transition i L x y := by
  obtain ⟨d,e,hd,he,hu,hv,h⟩ := exact_factors hp x.pos x.u_unit x.v_unit L hL
  let m := (i+2)*(x.a + 1) + x.a + d + e + 1
  have ha : x.a < m := by unfold m; omega
  have dm : d < p^m := lt_trans (by unfold m; omega : d < m) (Nat.lt_pow_self hp.one_lt)
  have em : e < p^m := lt_trans (by unfold m; omega : e < m) (Nat.lt_pow_self hp.one_lt)
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := new_residue x.pos x.u_unit hd hu ha.le dm
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := new_residue x.pos x.v_unit he hv ha.le em
  refine ⟨⟨m,p^m-d,p^m-e,by omega,hu₃,hv₃⟩, ?_,ha,hu₄,hv₄,hu₁,hu₂,hv₁,hv₂,?_⟩
  · change _ < m
    unfold m
    omega
  · simp only [Nat.sub_sub_self dm.le,Nat.sub_sub_self em.le]
    exact h

theorem stages (hp : p.Prime) (L : ℕ → Finset ℕ)
    (hL : ∀ i, ∀ q ∈ L i, q.Prime ∧ q ≠ p) (s : ℕ) :
    ∃ f : ℕ → Stage p, (f 0).a = s+1 ∧ (f 0).u = 1 ∧ (f 0).v = 1 ∧ ∀ i, Transition i (L i) (f i) (f (i+1)) := by
  choose y hy using fun (i : ℕ) (x : Stage p) => transition_exists hp x i (L i) (hL i)
  have hu : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  let x : Stage p := ⟨s+1,1,1,by omega,hu,hu⟩
  let f : ℕ → Stage p := Nat.rec x (fun i z => y i z)
  exact ⟨f,rfl,rfl,rfl,fun i => hy i (f i)⟩

def Fast (m : ℕ → ℕ) : Prop :=
  ∀ i, (i+2)*(m i+1) < m (i+1)

theorem fast_mono {m : ℕ → ℕ} (h : Fast m) : StrictMono m := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact lt_trans (lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < i+2))) (h i)

theorem fast_sparse {m : ℕ → ℕ} (h : Fast m) (b D : ℕ) (hD : 0 < D) :
    Sparse (fun i => b + D*m i) := by
  constructor
  · exact fun i j hij => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (fast_mono h hij) hD) _
  · intro d
    refine ⟨d * (b+D+1), fun n hn => ?_⟩
    calc
      d * (b+D*m n+1) ≤ d * ((b+D+1) * (m n+1)) := by
        apply Nat.mul_le_mul_left
        nlinarith
      _ = d * (b+D+1) * (m n+1) := by ring
      _ ≤ (n+2) * (m n+1) := Nat.mul_le_mul_right _ (by omega)
      _ < m (n+1) := h n
      _ ≤ b + D*m (n+1) :=
        le_trans (Nat.le_mul_of_pos_left _ hD) (Nat.le_add_left _ _)

end PadicBetti
