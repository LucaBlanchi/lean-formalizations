module

public import Proofs.ProgramWire

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
variable {w u v : ℤ_[p]} {j : ℕ} {c : Bool}

def H (p M : ℕ) (K : Type) [Field K] : Module.End K (Grid p M K) where
  toFun f x y := f (x + (1 + (p:ZMod (p^M))^2*x)) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit hp in
theorem H_right : H p M K = right K (h p M) := by
  apply LinearMap.ext
  intro f
  funext x y
  simp [H,right,mulx,muly,h,scale]

def plan (j : ℕ) (c : Bool) (w u v : ℤ_[p]) (M : ℕ) :=
  words p j (residue w M) (residue u M) (residue v M) c

abbrev Raw (j : ℕ) (c : Bool) (K : Type) (w u v : ℤ_[p]) (M : ℕ) :=
  Grid p M K × Grid p M K × (Ports (plan j c w u v M) → Grid p M K)

/-- The actual system over translations. Only the two generators and the
three marked powers appear. No averaging or division occurs here. -/
def valid (j : ℕ) (c : Bool) (K : Type) [Field K] (w u v : ℤ_[p]) (M : ℕ)
    (r : Raw j c K w u v M) : Prop :=
  (H p M K - 1) r.1 = 0 ∧ (A p M K ^ (p^4)-1) r.2.1 = r.1 ∧
  runs (A p M K) (H p M K) (plan j c w u v M) r.1 r.2.2


theorem H_period : H p M K ^ (p^M) = 1 := by
  rw [H_right,← right_pow,h_period,right_one]

theorem cut_period : (A p M K ^ (p^4)) ^ (p^M) = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,A_period,one_pow]

def D (p M : ℕ) (K : Type) [Field K] (l : Side → List Step) (i : Ports l) :=
  portOp (K := K) (V := Grid p M K) (A p M K) (H p M K) l i

def C (p M : ℕ) (K : Type) [Field K] (l : Side → List Step) (i : Ports l) :=
  centre (K := K) (V := Grid p M K) (A p M K) (H p M K) (p^M) l i

def cut (p M : ℕ) (K : Type) [Field K] := A p M K ^ (p^4) - 1
def chooseCut (p M : ℕ) (K : Type) [Field K] := invOn (K := K) (V := Grid p M K) (p^M) (A p M K ^ (p^4))

variable [NeZero (p : K)]

theorem valid_iff (r : Raw j c K w u v M) :
    valid j c K w u v M r ↔
      r.1 ∈ inputs j c K w u v M ∧ cut p M K r.2.1 = r.1 ∧
      ∀ i, D p M K (plan j c w u v M) i (r.2.2 i) =
        D p M K (plan j c w u v M) i (C p M K (plan j c w u v M) i r.1) := by
  have : NeZero ((p^M:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  have he : P p M K = cyc (p^M) (H p M K) := by rw [H_right]; exact P_right K
  rw [valid,runs_iff (A_period K) H_period,inputs,system_iff,he,comparisons_iff]
  constructor
  · rintro ⟨h,hh,ht,hu⟩
    refine ⟨⟨cyc_id h,?_,ht⟩,hh,hu⟩
    have e := (cyc_range (cut_period (M := M) (p := p) (K := K)) r.1).mp ⟨r.2.1,hh⟩
    rw [cyc,LinearMap.smul_apply,smul_eq_zero] at e
    exact e.resolve_left (inv_ne_zero (NeZero.ne _))
  · rintro ⟨⟨h,_,ht⟩,hh,hu⟩
    exact ⟨h ▸ cyc_fixed (H_period (p := p) (M := M) (K := K)) r.1,hh,ht,hu⟩

def compiled (j : ℕ) (c : Bool) (K : Type) [Field K] [NeZero (p : K)]
    (w u v : ℤ_[p]) (M : ℕ) : Submodule K (Raw j c K w u v M) where
  carrier := {r | valid j c K w u v M r}
  zero_mem' := by rw [Set.mem_ofPred,valid_iff]; simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred,valid_iff] at hx hy ⊢
    refine ⟨(inputs j c K w u v M).add_mem hx.1 hy.1,?_,fun i => ?_⟩
    · simp [hx.2.1,hy.2.1]
    · simp [hx.2.2 i,hy.2.2 i]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred,valid_iff] at hx ⊢
    refine ⟨(inputs j c K w u v M).smul_mem _ hx.1,?_,fun i => ?_⟩
    · simp [hx.2.1]
    · simp [hx.2.2 i]

theorem choose_spec (x : inputs j c K w u v M) :
    cut p M K (chooseCut p M K x.val)=x.val := by
  have : NeZero ((p^M:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  have e := x.property.2.1
  rw [cut,chooseCut,← Module.End.mul_apply,inverse_eq cut_period,LinearMap.sub_apply,
    Module.End.one_apply,cyc,LinearMap.smul_apply,e,smul_zero,sub_zero]

end PadicBetti.Affine
