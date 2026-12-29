module

public import Proofs.Average

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset SoficEntropy.System

lemma avg_comm {A D : Type} [Fintype A] [Fintype D] (f : A → D → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  rw [sum_comm]
  ring

variable {X Y B W : Type} [Fintype W] [Fintype X] [Fintype Y] [Fintype B]
variable {S : System X Y B W} {C Δ d : ℕ}

abbrev Words (I : Finset Y) (J : Finset W) (K : Finset B) := Bits K × Bits I × Bits J

def observe (I : Finset Y) (J : Finset W) (K : Finset B)
    (b : Bits B) (y : Bits Y) (z : Bits W) : Words I J K :=
  (fun i => b i,fun i => y i,fun i => z i)

variable {I : Finset Y} {J : Finset W} {K : Finset B}

def mode (t x : Words I J K) :=
  pairing t.1 x.1 + (pairing t.2.1 x.2.1 - pairing t.2.2 x.2.2)

omit [Fintype W] [Fintype Y] [Fintype B] in
lemma delta (x a : Words I J K) :
    (if x = a then 1 else (0:ℚ)) = avg (fun t => χ (mode t a) * χ (mode t x)) := by
  have he (t : Words I J K) : χ (mode t a) * χ (mode t x) = χ (mode t (a-x)) := by
    rw [← χ_sub]
    congr 1
    simp only [mode,Prod.fst_sub,Prod.snd_sub,map_sub]
    ring
  simp only [he]
  split
  next e =>
    subst x
    simp [mode,avg_const]
  next e =>
    obtain ⟨s,hs⟩ : ∃ s, mode s (a-x) ≠ 0 := by
      by_contra! h
      have ha (u : Bits K) : pairing (a-x).1 u = 0 := by
        rw [pairing_comm]; simpa [mode] using h (u,0,0)
      have hb (u : Bits I) : pairing (a-x).2.1 u = 0 := by
        rw [pairing_comm]; simpa [mode] using h (0,u,0)
      have hc (u : Bits J) : pairing (a-x).2.2 u = 0 := by
        rw [pairing_comm]; simpa only [mode,map_zero,LinearMap.zero_apply,zero_add,zero_sub,neg_eq_zero] using h (0,0,u)
      apply e
      symm
      apply sub_eq_zero.mp
      apply Prod.ext
      · funext i; rw [← pairing_shape (a-x).1 i,ha]; rfl
      apply Prod.ext
      · funext i; rw [← pairing_shape (a-x).2.1 i,hb]; rfl
      · funext i; rw [← pairing_shape (a-x).2.2 i,hc]; rfl
    let f := fun t => χ (mode t (a-x))
    have hneg : avg (fun t => (-1) * f t) = avg f := by
      refine avg_perm (Equiv.addLeft s) _ _ (fun t => ?_)
      have ht : mode (s+t) (a-x) = mode s (a-x) + mode t (a-x) := by
        simp only [mode,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
        ring
      change -1 * χ (mode t (a-x)) = χ (mode (s+t) (a-x))
      rw [ht,χ_add,show χ (mode s (a-x)) = -1 from ite_eq_right hs]
    rw [avg_smul,neg_one_mul] at hneg
    exact (neg_eq_self.mp hneg).symm

def restrictForm {A : Type} {L : Finset A} (u : Bits L) : Form A :=
  (pairing u).comp (LinearMap.pi (fun i : L => LinearMap.proj i.val))

lemma reads_restrict {A : Type} {L : Finset A} (u : Bits L) : reads L (restrictForm u) := by
  intro x y he
  exact congrArg (pairing u) (funext fun i : L => he _ i.property)

omit [Fintype X] in
lemma inversion (S : System X Y B W) (a : Bits B) (x : Words I J K) :
    S.law a (fun b y z => if observe I J K b y z = x then 1 else 0) =
    avg (fun t => χ (mode t x) * S.law a
      (fourier (restrictForm t.1) (restrictForm t.2.1) (restrictForm t.2.2))) := by
  simp only [law,delta]
  simp_rw [avg_comm (fun (t : ↥(S.solutions _)) (s : Words I J K) =>
    χ (mode s x) * χ (mode s (observe I J K _ t.val.1.val t.val.2)))]
  rw [avg_comm]
  simp_rw [avg_smul]
  rfl

/-- Lemma 1. This bound also works when I and K both have the full
budget independently of J. -/
theorem marginal_bound (h : Bounds S C Δ d) (I : Finset Y) (J : Finset W) (K : Finset B)
    (hy : I.card + Δ * (C * J.card) < d)
    (hb : K.card + Δ * (C * J.card) < d) (a : Words I J K) :
    S.law 0 (fun b y z => if observe I J K b y z = a then 1 else 0) =
    S.law S.star (fun b y z => if observe I J K b y z = a then 1 else 0) := by
  rw [inversion,inversion]
  congr 1
  funext t
  rw [same_fourier h I J K hy hb _ _ _ (reads_restrict _) (reads_restrict _) (reads_restrict _)]

end SoficEntropy
