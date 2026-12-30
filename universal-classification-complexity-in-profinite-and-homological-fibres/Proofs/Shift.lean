module

public import Proofs.Cycles
public import Mathlib.Algebra.Group.Prod

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}

abbrev Axis := Multiplicative ℤ
abbrev Pair (A : Type) := Axis × A

def slide (m : ℤ) (x : Pair A) : Pair A := (Multiplicative.ofAdd m * x.1,x.2)
def S (m : ℤ) : Raw (Pair A) M →+ Raw (Pair A) M := res (slide m)
def stay (x : Pair A) : Pair A := (1,x.2)
def H : Raw (Pair A) M →+ Raw (Pair A) M := K stay id

def Fixed (f : Raw (Pair A) M) := ∀ a : A, res ((1,a) * ·) f = f

variable {f g : Raw (Pair A) M}

lemma Fixed.sub (hf : Fixed f) (hg : Fixed g) : Fixed (f-g) := by
  intro a; rw [map_sub,hf a,hg a]
lemma Fixed.add (hf : Fixed f) (hg : Fixed g) : Fixed (f+g) := by
  intro a; rw [map_add,hf a,hg a]
lemma Fixed.shift (hf : Fixed f) (m : ℤ) : Fixed (S m f) := by
  intro a
  unfold S
  rw [res_res,show slide m ∘ ((1,a) * ·) = ((1,a) * ·) ∘ slide m from by
    funext x; simp [slide],← res_res,hf a]
lemma Fixed.homotopy (hf : Fixed f) : Fixed (H f) := by
  intro a
  have he := congrArg H (hf a)
  unfold H at *
  rw [res_k,← he,k_res]
  simp [Function.comp_def,stay]
lemma Fixed.der (hf : Fixed f) : Fixed (d f) := by
  intro a; rw [res_d,hf a]
lemma Invariant.fixed (hf : Invariant f) : Fixed f := fun _ => hf.eq _
lemma Invariant.slide (hf : Invariant f) (m : ℤ) : S m f = f := by
  have he : (Ordinary.slide m : Pair A → Pair A) = ((Multiplicative.ofAdd m,1) * ·) := by
    funext x; ext <;> simp [Ordinary.slide]
  rw [S,he,hf.eq]
omit [CommGroup A] in
lemma S_add (i j : ℤ) (f : Raw (Pair A) M) : S (i+j) f = S i (S j f) := by
  rw [S,S,S,res_res]
  congr 2
  funext x; simp [slide,add_comm i j,mul_assoc]
omit [CommGroup A] in
lemma S_zero (f : Raw (Pair A) M) : S 0 f = f := by
  rw [S,show (slide 0 : Pair A → Pair A) = id from by funext x; simp [slide],res_id]
omit [CommGroup A] in
lemma S_d (m : ℤ) (f : Raw (Pair A) M) : S m (d f) = d (S m f) := res_d _ _

lemma Fixed.total (hf : Fixed f) (he : S 1 f = f) : Invariant f := by
  have e (i : ℤ) : S i f = f := by
    induction i using Int.induction_on with
    | zero => exact S_zero _
    | succ i ih => rw [S_add,he,ih]
    | pred i ih =>
      rw [← he,← S_add (-(i:ℤ)-1) 1,sub_add_cancel,ih,he]
  rintro ⟨x,a⟩
  have h : (((x,a) * ·) : Pair A → _) = slide x.toAdd ∘ ((1,a) * ·) := by
    funext w; ext <;> simp [slide]
  change res ((x,a) * ·) f = f
  rw [h,← res_res,show res (slide x.toAdd) f = f from e _,hf a]

end ProfiniteFibres.Ordinary
