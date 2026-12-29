module

public import Proofs.TensorForm

/-! Composition of the one-letter pricing constraints. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A U V B : Type} [Fintype X] [Fintype U]
  {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {z : ℝ} {P : MetricForm X}

theorem reduce_inner {Q : MetricForm U} (h : valid enc R p z P) (hQ : positive Q)
    (v : U → Vec X) (i : A) :
    z^2 * Q (reduce P (fun u => toggle enc i (v u))) ≤ Q (reduce P v) := by
  have he : reduce (P-z^2 • switchForm enc i P) v =
      reduce P v - z^2 • reduce P (fun u => toggle enc i (v u)) := by
    ext a b
    simp only [reduce,LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,switchForm,LinearMap.coe_mk,AddHom.coe_mk]
    congr 3;ext;simp [average,signAt,toggle];ring
  have ht := positive_psd hQ (reduce_psd _ (h.switched i) v)
  rw [he,map_sub,map_smul,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

omit [Fintype X] in
theorem reduce_outer {Q : MetricForm U} {enc' : U → Cube B} {S : U → V → Prop} {q : Vec U}
    (h : valid enc' S q z Q) (hP : positive P) (v : U → Vec X) (i : B) :
    z^2 * Q (reduce P (fun u => signAt enc' i u • v u)) ≤ Q (reduce P v) := by
  have ht := positive_psd (h.switched i) (reduce_psd _ hP v)
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_nonneg] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  simp only [switchForm,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1;ext a b
  simp only [reduce]
  rw [← smul_eq_mul,← map_smul]
  congr 1;ext;simp [average];ring

def rights (R : X → Y → Prop) (n : ℕ) (x : Word X n) (y : Word Y n) := ∀ i,R (x i) (y i)

def masses (p : Vec X) (n : ℕ) (x : Word X n) := ∏ i,p (x i)

def codes (enc : X → Cube A) (n : ℕ) : Word X n → Cube (Fin n × A) := input enc

def consWords (X : Type) (n : ℕ) : X × Word X n ≃ Word X (n+1) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0,fun j => x j.succ)
  left_inv x := by ext <;>simp
  right_inv x := by ext i;cases i using Fin.cases <;>simp

theorem masses_law (hp : law p) (n : ℕ) : law (masses p n) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => hp.1 _,?_⟩
  simpa [payoff,masses] using payoff_const hp n 1

omit [Fintype X] in
theorem masses_cons (p : Vec X) {n : ℕ} (a : X) (x : Word X n) :
    masses p (n+1) (Fin.cons a x) = p a * masses p n x := by simp [masses,Fin.prod_univ_succ]

omit [Fintype X] in
theorem rights_cons (R : X → Y → Prop) {n : ℕ} (a : X) (x : Word X n) (o : Word Y (n+1)) :
    rights R (n+1) (Fin.cons a x) o ↔ R a (o 0) ∧ rights R n x (fun j => o j.succ) := by
  simp [rights,Fin.forall_iff_succ]

theorem accepted_cons {n : ℕ} (R : X → Y → Prop) (p : Vec X) (o : Word Y (n+1))
    (v : Vec (Word X (n+1))) :
    accepted (rights R (n+1)) (masses p (n+1)) o v =
      ∑ a, if R a (o 0) then p a * accepted (rights R n) (masses p n)
        (fun j => o j.succ) (fun x => v (Fin.cons a x)) else 0 := by
  unfold accepted
  rw [← (consWords X n).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : R a (o 0) <;>simp [consWords,rights_cons,h,masses_cons,mul_sum,mul_ite,mul_assoc]

def nest {n : ℕ} (P : MetricForm X) (Q : MetricForm (Word X n)) : MetricForm (Word X (n+1)) :=
  extendForm (fun a x => Fin.cons a x) Q P

theorem nest_switch [Nonempty Y] [Nonempty V] (h : valid enc R p z P) (hp : law p)
    {n : ℕ} {Q : MetricForm (Word X n)} {S : Word X n → V → Prop}
    (k : valid (codes enc n) S (masses p n) z Q) :
    ∀ i v,z^2 * DirectProduct.nest P Q (ray (toggle (codes enc (n+1)) i v)) ≤
      DirectProduct.nest P Q (ray v) := by
  have hQ : positive Q := k.pos (masses_law hp _)
  rintro ⟨i,j⟩ v
  let u (a : X) (x : Word X n) := v (Fin.cons a x)
  change z^2 * P (reduce Q (fun a x => toggle (codes enc (n+1)) (i,j) v (Fin.cons a x))) ≤
    P (reduce Q u)
  cases i using Fin.cases with
  | zero =>
    have e : (fun a x => toggle (codes enc (n+1)) (0,j) v (Fin.cons a x)) =
        fun a => signAt enc j a • u a := by ext;simp [toggle,codes,phase,input,u,signAt]
    rw [e]
    exact reduce_outer h hQ u j
  | succ i =>
    have e : (fun a x => toggle (codes enc (n+1)) (i.succ,j) v (Fin.cons a x)) =
        fun a => toggle (codes enc n) (i,j) (u a) := by
          ext a x
          unfold toggle codes input
          rfl
    rw [e]
    exact reduce_inner k (h.pos hp) u _

theorem valid.nest [Nonempty Y] (h : valid enc R p z P) (hp : law p)
    {n : ℕ} {Q : MetricForm (Word X n)}
    (k : valid (codes enc n) (rights R n) (masses p n) z Q) :
    valid (codes enc (n+1)) (rights R (n+1)) (masses p (n+1)) z (DirectProduct.nest P Q) := by
  have hQ : positive Q := k.pos (masses_law hp _)
  constructor
  · intro o v
    let u (a : X) (x : Word X n) := v (Fin.cons a x)
    refine le_trans ?_ (h.psd (o 0) (reduce_psd _ hQ u))
    change _ ≤ ∑ a, if R a (o 0) then p a * reduce Q u a a else 0
    rw [accepted_cons]
    refine sum_le_sum fun a _ => ?_
    rw [reduce_diag]
    split
    · exact mul_le_mul_of_nonneg_left (k.1 _ _) (hp.1 _)
    · exact le_rfl
  exact nest_switch h hp k

def scalarForm (X : Type) : MetricForm (Word X 0) where
  toFun H := H Fin.elim0 Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem iterate [Nonempty Y] (h : valid enc R p z P) (hp : law p) (n : ℕ) :
    ∃ Q,valid (codes enc n) (rights R n) (masses p n) z Q ∧ Q 1 = (P 1)^n := by
  induction n with
  | zero =>
    refine ⟨scalarForm X,⟨fun a v => ?_,fun i => Fin.elim0 i.1⟩,by simp [scalarForm]⟩
    rw [accepted,Fintype.sum_unique]
    have he : (default : Word X 0) = Fin.elim0 := Subsingleton.elim _ _
    simp [he,scalarForm,rights,masses,ray,pow_two]
  | succ n ih =>
    obtain ⟨Q,hQ,hq⟩ := ih
    refine ⟨_,h.nest hp hQ,?_⟩
    rw [DirectProduct.nest,extend_unit,hq,pow_succ]

end DirectProduct
