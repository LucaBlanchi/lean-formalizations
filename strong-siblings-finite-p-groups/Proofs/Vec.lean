module
public import Proofs.Data
public import Mathlib.Tactic.Abel
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]

set_option linter.unusedSectionVars false
abbrev V (p : ℕ) (K : Type) := W p K × W p K
abbrev Z (p : ℕ) := V p (ZMod p)

def bar (p : ℕ) [Fact p.Prime] : V p K →+ K × K :=
  (red p).toAddMonoidHom.prodMap (red p).toAddMonoidHom
def liftV (p : ℕ) [Fact p.Prime] (x : K × K) : V p K := (up p x.1,up p x.2)
def small (p : ℕ) [Fact p.Prime] [CharP K p] : K × K →+ V p K :=
  (inc p).prodMap (inc p)

@[simp] theorem bar_fst (v : V p K) : (bar p v).1 = red p v.1 := rfl
@[simp] theorem bar_snd (v : V p K) : (bar p v).2 = red p v.2 := rfl
@[simp] theorem small_fst (v : K × K) : (small p v).1 = inc p v.1 := rfl
@[simp] theorem small_snd (v : K × K) : (small p v).2 = inc p v.2 := rfl

@[simp] theorem bar_small (x : K × K) : bar p (small p x) = 0 := by apply Prod.ext <;> simp
@[simp] theorem bar_lift (x : K × K) : bar p (liftV p x) = x := by apply Prod.ext <;> simp [liftV]
@[simp] theorem small_bar (x : V p K) : small p (bar p x) = p • x := by apply Prod.ext <;> simp

theorem small_inj : Function.Injective (small p (K := K)) := by
  intro x y he
  exact Prod.ext (inc_inj (congrArg Prod.fst he)) (inc_inj (congrArg Prod.snd he))

theorem ker_bar {x : V p K} (h : bar p x = 0) : ∃ t, x = small p t := by
  obtain ⟨a,ha⟩ := ker_red (show red p x.1 = 0 from congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := ker_red (show red p x.2 = 0 from congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem ker_bar' {x : V p K} (h : bar p x = 0) : ∃ t, x = p • t := by
  obtain ⟨t,rfl⟩ := ker_bar h
  exact ⟨liftV p t,rfl⟩

theorem det_onto {x : K × K} (hx : x ≠ 0) (t : K) :
    ∃ y : K × K, x.1*y.2 - y.1*x.2 = t := by
  by_cases h : x.1 = 0
  · have hn : x.2 ≠ 0 := fun q => hx (Prod.ext h q)
    exact ⟨(-t/x.2,0),by simp [div_mul_cancel₀ _ hn]⟩
  exact ⟨(0,t/x.1),by simp [mul_div_cancel₀ _ h]⟩

namespace Data
variable (D : Data p K)
def u (d : K) : W p K := up p D.α + inc p d
@[simp] theorem red_u (d : K) : red p (D.u d) = D.α := by simp [u]

def c (d : K) (x y : V p K) : Z p := (D.φ (x.1*y.2),D.φ (D.u d*(x.1*y.2)))
def b (d : K) (x y : V p K) : Z p := D.c d x y - D.c d y x
def β (x y : K × K) : ZMod p × ZMod p :=
  (D.f (x.1*y.2-y.1*x.2),D.f (D.α*(x.1*y.2-y.1*x.2)))

@[simp] theorem c_zero (d : K) (x : V p K) : D.c d x 0 = 0 := by simp [c]
@[simp] theorem zero_c (d : K) (x : V p K) : D.c d 0 x = 0 := by simp [c]
theorem c_add (d : K) (x y z : V p K) : D.c d x (y+z) = D.c d x y + D.c d x z := by
  simp [c,mul_add,Prod.mk_add_mk]
theorem add_c (d : K) (x y z : V p K) : D.c d (x+y) z = D.c d x z + D.c d y z := by
  simp [c,add_mul,mul_add,Prod.mk_add_mk]
theorem b_add (d : K) (x y z : V p K) : D.b d x (y+z) = D.b d x y + D.b d x z := by
  rw [b,b,b,c_add,add_c]; abel

theorem bar_b (d : K) (x y : V p K) : bar p (D.b d x y) = D.β (bar p x) (bar p y) := by
  apply Prod.ext <;> simp [b,c,β,mul_sub]
theorem b_small (d : K) (x : K × K) (y : V p K) :
    D.b d (small p x) y = small p (D.β x (bar p y)) := by
  apply Prod.ext <;> simp [b,c,β,mul_sub]
theorem small_b (d : K) (x : V p K) (y : K × K) :
    D.b d x (small p y) = small p (D.β (bar p x) y) := by
  apply Prod.ext <;> simp [b,c,β,mul_sub]
theorem β_onto {x : K × K} (hx : x ≠ 0) : Function.Surjective (D.β x) := by
  rintro ⟨a,b⟩
  obtain ⟨t,ht,ht'⟩ := D.onto_pair a b
  obtain ⟨y,hy⟩ := det_onto hx t
  exact ⟨y,by simp [β,hy,ht,ht']⟩
theorem b_onto (d : K) {x : V p K} (hx : bar p x ≠ 0) : Function.Surjective (D.b d x) := by
  intro z
  obtain ⟨y,hy⟩ := D.β_onto hx (bar p z)
  obtain ⟨t,ht⟩ := ker_bar (x := z - D.b d x (liftV p y)) (by simp [bar_b,hy])
  obtain ⟨w,hw⟩ := D.β_onto hx t
  exact ⟨liftV p y + small p w, by rw [b_add,small_b,hw,← ht]; abel⟩

