module

public import Proofs.FreePair

@[expose] public noncomputable section

namespace ProfiniteFibres.Doubling

def rels : Set (FreeGroup Bool) := {FreeGroup.of true * FreeGroup.of false *
  (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ 2)⁻¹}

abbrev BS := PresentedGroup rels
instance rel_finite : Finite rels := by unfold rels; infer_instance

abbrev a : BS := PresentedGroup.of false
abbrev b : BS := PresentedGroup.of true

lemma rule : b*a*b⁻¹=a^2 := by
  have he := PresentedGroup.one_of_mem (rels:=rels) (x:=FreeGroup.of true * FreeGroup.of false *
    (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ 2)⁻¹) rfl
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv,map_pow] at he
  exact he

def gen (x : BS) : Z →* BS := zpowersHom BS x

def level : BS →* Z := PresentedGroup.toGroup
  (f:=fun i => if i then Multiplicative.ofAdd 1 else 1)
  (by intro r h; obtain rfl := Set.mem_singleton_iff.mp h; simp)

def tau : Equiv.Perm ℚ := Equiv.addRight 1

def double : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 (by norm_num)

lemma scales : double*tau*double⁻¹ = tau^2 := by
  rw [mul_inv_eq_iff_eq_mul,pow_two]
  apply Equiv.ext
  intro x
  change 2*(x+1) = 2*x+1+1
  ring

def affine : BS →* Equiv.Perm ℚ := PresentedGroup.toGroup
  (f:=fun i => if i then double else tau)
  (by intro r h; obtain rfl := Set.mem_singleton_iff.mp h; simp [scales])

lemma tau_pow (k : ℤ) (x : ℚ) : (tau^k) x = x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k:ℤ),zpow_add,zpow_one,Equiv.Perm.mul_apply,ih]
    change x + _ + 1 = _
    push_cast; ring
  | pred k ih =>
    rw [sub_eq_neg_add,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply,ih]
    simp [tau]
    ring

lemma gen_b (k : Z) : level (gen b k) = k := by
  simp [gen,b,level]
  apply Multiplicative.toAdd.injective; simp

lemma gen_a (k : Z) : level (gen a k) = 1 := by
  simp [gen,a,level]

lemma inject_a : Function.Injective (gen a) := by
  intro x y he
  have eq := congrArg (fun z => affine z 0) he
  simp [gen,affine,a,tau_pow] at eq
  exact Multiplicative.toAdd.injective eq

lemma inject_b : Function.Injective (gen b) :=
  Function.LeftInverse.injective gen_b

lemma independent (x y : Z) (h : gen a x = gen b y) : x = 1 ∧ y = 1 := by
  have hy : y = 1 := by rw [← gen_b y,← h,gen_a]
  exact ⟨inject_a (by rw [h,hy,map_one,map_one]),hy⟩

end ProfiniteFibres.Doubling
