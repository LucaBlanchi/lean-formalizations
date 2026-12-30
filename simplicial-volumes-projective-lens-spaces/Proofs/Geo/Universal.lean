module

public import Proofs.Geo.Equality

/-! A standard singular cycle testing all complementary carry products at every prime divisor. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {G : Type} [AddCommGroup G] {D E : Type} [AddCommGroup D] [AddCommGroup E]

def stdSum (r : ℕ) [NeZero r] : ℕ → (Word (ZMod r) → D) → D
  | 0,f => f [1]
  | k+1,f => ∑ a : ZMod r, stdSum r k (fun w => f (1::a::w))

lemma std_map (l : D →+ E) (f : Word (ZMod r) → D) :
    l (stdSum r k f) = stdSum r k (fun w => l (f w)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [stdSum,map_sum,ih]

lemma std_congr (f g : Word (ZMod r) → D)
    (e : ∀ w, w.length = 2*k+1 → f w = g w) : stdSum r k f = stdSum r k g := by
  induction k generalizing f g with
  | zero => exact e _ rfl
  | succ k ih =>
    rw [stdSum,stdSum]
    exact sum_congr rfl fun _ _ => ih _ _ (fun w h => e _ (by simp;omega))

lemma std_comm (f : ZMod r → Word (ZMod r) → D) :
    ∑ a, stdSum r k (f a) = stdSum r k (fun w => ∑ a, f a w) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [stdSum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => ih (fun a w => f a (1::j::w))

lemma double_signed (f : Word (ZMod r) → A) (a : ZMod r) (w : Word (ZMod r))
    (h : w ≠ []) :
    ∑ b, signed f (a::b::w) = ∑ b, signed (fun v => f (a::b::v)) w := by
  cases w with
  | nil => contradiction
  | cons d w =>
    have e : ∑ b, f ((a+b)::d::w) = ∑ b, f (b::d::w) :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
    have z : ∑ b, f (a::(b+d)::w) = ∑ b, f (a::b::w) :=
      Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
    simp only [signed,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,signedRest,
      sum_sub_distrib,e,z]
    abel

lemma std_signed (f : Word (ZMod r) → A) : stdSum r k (signed f) = 0 := by
  induction k generalizing f with
  | zero => simp [stdSum,signed,signedRest]
  | succ k ih =>
    rw [stdSum,std_comm]
    refine Eq.trans (std_congr _ (fun w =>
      ∑ b : ZMod r, signed (fun v => f (1::b::v)) w) ?_) ?_
    · intro w e
      exact double_signed f _ _ (fun q => by simp [q] at e)
    rw [←std_comm (fun b => signed (fun v => f (1::b::v)))]
    simp [ih]

lemma std_test (l : 1 < r) (z : (r:A) = 0) (e : Fin k → Bool) :
    stdSum r k (tests (A:=A) e) = 1 := by
  have t : (1:ZMod r).val = 1 := ZMod.val_one'' l.ne'
  have negval : (-1:ZMod r).val = r-1 := by cases r with | zero => omega | succ r => exact ZMod.val_neg_one r
  induction k with
  | zero => rw [stdSum,tests,t,Nat.cast_one]
  | succ k ih =>
    rw [stdSum]
    have w (a : ZMod r) : stdSum r k (fun v => tests (A:=A) e (1::a::v)) =
        tile (e 0) 1 a := by
      have g := std_map (r:=r) (k:=k) (AddMonoidHom.mulLeft (tile (A:=A) (e 0) 1 a))
        (tests (e ∘ Fin.succ))
      rw [ih] at g
      change tile (A:=A) (e 0) 1 a * 1 = _ at g
      rw [mul_one] at g
      exact g.symm
    have d : ∑ a : ZMod r, (digit 1 a : A) = 1 := by
      rw [sum_eq_single (-1)]
      · simp [digit,t,negval,show r ≤ 1 + (r-1) by omega]
      · intro a _ ha
        have b : 1 + a.val < r := by
          have j := ZMod.val_lt a
          have u : a.val ≠ r-1 := fun q => ha (ZMod.val_injective _ (by rw [q,negval]))
          omega
        simp [digit,t,b.not_ge]
      simp
    simp only [w,tile,sum_sub_distrib,d,sum_const,card_univ,ZMod.card,←Nat.cast_smul_eq_nsmul A,
      z,zero_smul,sub_zero]

lemma std_cycle (h : Order N r) (q : 2*k+2 ≤ N) :
    bd (stdSum r k (put (A:=A) h q)) = 0 := by
  ext x
  let g : Sc A (Lens h) (2*k+1) →ₗ[A] A := Finsupp.lapply x
  change g (bd _) = 0
  rw [←LinearMap.comp_apply,←LinearMap.toAddMonoidHom_coe,std_map]
  exact (std_congr _ (signed (g ∘ put h (by omega : 2*k+1 ≤ N))) (fun w e => put_face h q g _ e)).trans (std_signed _)

lemma std_value (h : Order N r) (q : 2*k+2 ≤ N) (f : Word (ZMod r) → A) :
    pair h _ f (stdSum r k (put h q)) = stdSum r k f := by
  rw [←LinearMap.toAddMonoidHom_coe,std_map]
  apply std_congr
  intro w e
  simp [put,e,read_realize]

end CyclicBar.Geo
