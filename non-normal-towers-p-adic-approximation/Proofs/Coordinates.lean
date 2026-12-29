module

public import Proofs.Factors

@[expose] public noncomputable section

namespace NonNormalTower.Mapping

variable {p A : ℕ} [hp : Fact p.Prime] {Y : Type} {α : Motion (Bg A) Y}

def period (p : ℕ) {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (u : Orbits α) :=
  p^rank p (stable A) α u.out

def modulus (p : ℕ) {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (u : Orbits α) :=
  A^period p α u - 1

instance (p : ℕ) [Fact p.Prime] (α : Motion (Bg A) Y) (u : Orbits α) :
    NeZero (period p α u) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

lemma loop_heights (h : HasPOrders p α) (u : Orbits α) :
    (∃ g, α g u.out = u.out ∧ ht (stable A) g = period p α u) ∧
    ∀ g, α g u.out = u.out → (period p α u : ℤ) ∣ ht (stable A) g := by
  have hh := subgroup_height (p := p) (onto A) (fix α u.out) (by
    intro g
    obtain ⟨j,hj⟩ := h g
    exact ⟨j,by change α (g^(p^j)) u.out = u.out; rw [map_pow, hj]; rfl⟩)
  rw [period,Nat.cast_pow]
  exact hh

def mover (α : Motion (Bg A) Y) (y : Y) :=
  ((same_iff _ _ _).mp (cls_out (cls α y))).choose

lemma moves (α : Motion (Bg A) Y) (y : Y) :
    α (mover α y) (cls α y).out = y :=
  ((same_iff _ _ _).mp (cls_out (cls α y))).choose_spec

def coord (p : ℕ) (α : Motion (Bg A) Y) (y : Y) :=
  ((ht (stable A) (mover α y) : ℤ) : ZMod (period p α (cls α y))).val

lemma coord_unique (h : HasPOrders p α) {g : Bg A} {y : Y}
    (hg : α g (cls α y).out = y) :
    coord p α y = ((ht (stable A) g : ℤ) : ZMod (period p α (cls α y))).val := by
  unfold coord
  congr 1
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← neg_add_eq_sub, ← ht_inv, ← ht_mul]
  apply (loop_heights h _).2
  simp [moves]
  rw [← hg]
  simp

lemma base_zero (h : HasPOrders p α) (u : Orbits α) : coord p α u.out = 0 := by
  rw [coord_unique h (g := 1) (by simp)]
  simp [ht]

lemma coord_step (h : HasPOrders p α) (g : Bg A) (y : Y) :
    coord p α (α g y) = ((ht (stable A) g + ht (stable A) (mover α y) : ℤ) :
      ZMod (period p α (cls α y))).val := by
  rw [coord_unique h (g := g*mover α y) (by simp [moves]), ht_mul, cls_move]

lemma same_x (h : HasPOrders p α) (j : ℤ) (y : Y) :
    coord p α (α (x A^j) y) = coord p α y := by
  rw [coord_step h, ht_zpow, ht_x, mul_zero, zero_add]; rfl

lemma next_t (h : HasPOrders p α) (y : Y) :
    coord p α (α (t A) y) ≡ coord p α y + 1 [MOD period p α (cls α y)] := by
  rw [coord_step h, ht_t, coord, ← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Int.cast_add,Int.cast_one,add_comm]

lemma short_path (h : HasPOrders p α) (y : Y) :
    ∃ g, α g (cls α y).out = y ∧ ht (stable A) g = coord p α y := by
  have hd : (period p α (cls α y) : ℤ) ∣ (coord p α y : ℤ) - ht (stable A) (mover α y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,Int.cast_natCast,coord,
      ZMod.natCast_zmod_val,sub_self]
  obtain ⟨z,hz⟩ := hd
  obtain ⟨g,hg,hg'⟩ := (loop_heights h (cls α y)).1
  have hpow : α (g^z) (cls α y).out = (cls α y).out :=
    (fix α (cls α y).out).zpow_mem hg z
  exact ⟨mover α y * g^z, by rw [map_mul,Equiv.Perm.mul_apply,hpow,moves],
    by rw [ht_mul, ht_zpow, hg', mul_comm z, ← hz]; ring⟩

end NonNormalTower.Mapping
