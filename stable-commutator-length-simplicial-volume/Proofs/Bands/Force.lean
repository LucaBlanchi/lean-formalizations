module
public import Proofs.Bands.Character

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C E : Set (K × ℝ)} {x y : K} {a b : ℝ}

lemma Sound.enlargeOne (h : Sound C) (x : K) (a : ℝ)
    (test : ∀ (n : ℕ) (b : ℝ), ((x^n)⁻¹,b) ∈ C → b+n*a ≤ 0) :
    C ⊆ adjoin C x a ∧ (x,a) ∈ adjoin C x a ∧ Sound (adjoin C x a) := by
  have sub : C ⊆ adjoin C x a := fun ⟨y,b⟩ he => ⟨y,b,0,he,by simp⟩
  refine ⟨sub,⟨1,0,1,h.unit,by simp⟩,sub h.unit,?_,fun g k => sub (h.comm g k),?_⟩
  · rintro _ _ _ _ ⟨g,b,n,hg,e1⟩ ⟨k,c,m,hk,e2⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
    exact ⟨_,_,n+m,h.mul hg (h.cj hk (x^n)),by
      congr 1
      · simp [pow_add,mul_assoc]
      push_cast;ring⟩
  rintro a' ⟨y,b,n,hy,he⟩
  obtain ⟨g,rfl⟩ := Prod.mk.inj he
  rw [eq_comm,mul_eq_one_iff_eq_inv] at g
  subst y
  exact test _ _ hy

lemma force (h : Sound C) (x : K) (a : ℝ)
    (backwards : ∀ z b, (z,b) ∈ C → (z⁻¹,b) ∈ C)
    (test : ∀ (n : ℕ) (b : ℝ), ((x^n)⁻¹,b) ∈ C → b+n*a ≤ 0) :
    ∃ V, C ⊆ V ∧ Sound V ∧ Named V x ∧ (x,a) ∈ V := by
  obtain ⟨u,v,t⟩ := h.enlargeOne x a test
  by_cases e : ∃ (n : ℕ) (b : ℝ), 0 < n ∧ ((x^n)⁻¹,b) ∈ C
  · obtain ⟨n,b,hp,hb⟩ := e
    refine ⟨_,u,t,⟨⟨_,v⟩,?_⟩,v⟩
    cases n with
    | zero => omega
    | succ n =>
      have he := t.mul (u hb) (t.pow v n)
      rw [pow_succ,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at he
      exact ⟨_,he⟩
  have he (n : ℕ) (b : ℝ) (hb : ((x⁻¹^n)⁻¹,b) ∈ adjoin C x a) : b+n*(-a) ≤ 0 := by
    obtain ⟨z,c,m,hz,q⟩ := hb
    obtain ⟨hx,rfl⟩ := Prod.mk.inj q
    rw [inv_pow,inv_inv] at hx
    by_cases hm : m = n
    · subst m
      have := mul_right_cancel (a := z) (c := 1) (b := x^n) (by rw [← hx,one_mul])
      subst z;linarith [h.check hz]
    exfalso
    apply e
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · refine ⟨n-m,c,by omega,?_⟩
      have : z = x^(n-m) := by
        apply mul_right_cancel (b := x^m)
        rw [← hx,← pow_add,Nat.sub_add_cancel hlt.le]
      rw [← this];exact backwards z _ hz
    refine ⟨m-n,c,by omega,?_⟩
    have hh : z * x^(m-n) = 1 := by
      apply mul_right_cancel (b := x^n)
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le,← hx,one_mul]
    rw [← mul_eq_one_iff_eq_inv.mp hh];exact hz
  obtain ⟨f,g,j⟩ := t.enlargeOne x⁻¹ (-a) he
  exact ⟨_,u.trans f,j,⟨⟨_,f v⟩,⟨_,g⟩⟩,f v⟩

end DiagonalAmalgam.Bands
