module

public import Proofs.Diagonal

/- The prime-to-p torsion in a finitely generated abelian group is the
torsion retained after tensoring with ℤ[1/p]. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {p n m : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

def Away (p : ℕ) (M : Type) [AddCommGroup M] :=
  {x : M // ∃ m : ℕ, m.Coprime p ∧ m • x = 0}

def awayEquiv (p : ℕ) (e : M ≃+ N) : Away p M ≃ Away p N where
  toFun x := ⟨e x.val, by
    obtain ⟨m,hm,hx⟩ := x.property
    exact ⟨m,hm, by rw [← map_nsmul,hx,map_zero]⟩⟩
  invFun x := ⟨e.symm x.val, by
    obtain ⟨m,hm,hx⟩ := x.property
    exact ⟨m,hm, by rw [← map_nsmul,hx,map_zero]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)

lemma away_prod (p : ℕ) (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    Nat.card (Away p (M × N)) = Nat.card (Away p M) * Nat.card (Away p N) := by
  let e : Away p (M × N) ≃ Away p M × Away p N :=
    { toFun := fun x => (⟨x.val.1,by
        obtain ⟨m,hm,hx⟩ := x.property
        exact ⟨m,hm,congrArg Prod.fst hx⟩⟩,
      ⟨x.val.2,by
        obtain ⟨m,hm,hx⟩ := x.property
        exact ⟨m,hm,congrArg Prod.snd hx⟩⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),by
        obtain ⟨m,hm,hx⟩ := x.1.property
        obtain ⟨n,hn,hy⟩ := x.2.property
        exact ⟨m*n,hm.mul_left hn,Prod.ext
          (by simp [mul_comm m n,mul_smul,hx]) (by simp [mul_smul,hy])⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod]

lemma away_pi {ι : Type} [Fintype ι] (p : ℕ) (M : ι → Type) [∀ i, AddCommGroup (M i)] :
    Nat.card (Away p (∀ i, M i)) = ∏ i, Nat.card (Away p (M i)) := by
  let e : Away p (∀ i, M i) ≃ ∀ i, Away p (M i) :=
    { toFun := fun x i => ⟨x.val i, by
        obtain ⟨m,hm,hx⟩ := x.property
        exact ⟨m,hm,congrFun hx i⟩⟩
      invFun := fun x => ⟨fun i => (x i).val,by
        choose m hm hx using fun i => (x i).property
        refine ⟨∏ i, m i,Nat.Coprime.prod_left fun i _ => hm i,?_⟩
        funext i
        obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
        rw [Pi.smul_apply,hn,mul_comm,mul_smul,hx,smul_zero]
        rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]

lemma away_mod_pow (p n : ℕ) :
    Nat.card (Away p (ZMod (p^n))) = 1 := by
  let z : Away p (ZMod (p^n)) := ⟨0,1,Nat.coprime_one_left p,by simp⟩
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩,⟨z⟩⟩
  have hz (v : Away p (ZMod (p^n))) : v.val = 0 := by
    obtain ⟨m,hm,hv⟩ := v.property
    let U := ZMod.unitOfCoprime m (hm.pow_right n)
    rw [nsmul_eq_mul] at hv
    exact U.isUnit.mul_right_eq_zero.mp hv
  exact Subtype.ext ((hz x).trans (hz y).symm)

lemma away_unit (h : m.Coprime p) : Nat.card (Away p (ZMod m)) = m := by
  let e : Away p (ZMod m) ≃ ZMod m :=
    { toFun := fun v => v.val
      invFun := fun v => ⟨v,m,h,by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_zmod]

lemma away_cyclic (h : m.Coprime p) (n : ℕ) :
    Nat.card (Away p (ZMod (p^n*m))) = m := by
  let e := (ZMod.chineseRemainder (h.symm.pow_left n)).toAddEquiv
  rw [Nat.card_congr (awayEquiv p e),away_prod,away_mod_pow,away_unit h,one_mul]

end NonNormalTower
