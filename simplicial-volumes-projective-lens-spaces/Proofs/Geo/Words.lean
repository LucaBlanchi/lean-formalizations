module

public import Proofs.Geo.Draw
public import Proofs.Defs

/-! Successive differences of vertex labels and the signed bar faces. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

variable {G : Type} [AddCommGroup G]

def edges : {n : ℕ} → (Fin (n+1) → G) → Word G
  | 0,_ => []
  | n+1,v => (v 1 - v 0) :: edges (n:=n) (v ∘ Fin.succ)

lemma edges_len (v : Fin (n+1) → G) : (edges v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [edges,List.length_cons,ih]

lemma edges_add (v : Fin (n+1) → G) (a : G) :
    edges (fun i => a + v i) = edges v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [edges,edges,add_sub_add_left_eq_sub]
    exact congrArg (_ :: ·) (ih (v ∘ Fin.succ))

lemma edges_det (v w : Fin (n+1) → G) (e : edges v = edges w) :
    ∃ a : G, v = fun i => a + w i := by
  induction n with
  | zero =>
    exact ⟨v 0 - w 0,funext fun i => by have : i = 0 := by omega
                                        subst i;rw [sub_add_cancel]⟩
  | succ n ih =>
    rw [edges,edges,List.cons.injEq] at e
    obtain ⟨a,p⟩ := ih _ _ e.2
    refine ⟨a,funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have q : v 1 = a+w 1 := congrFun p 0
      have l := e.1
      rw [q] at l
      exact sub_right_injective (l.trans (add_sub_add_left_eq_sub _ _ a).symm)
    | succ i => exact congrFun p i

lemma edges_all (w : Word G) (e : w.length = n) :
    ∃ v : Fin (n+1) → G, edges v = w := by
  subst n
  induction w with
  | nil => exact ⟨fun _ => 0,rfl⟩
  | cons a w ih =>
    obtain ⟨v,p⟩ := ih
    refine ⟨Fin.cases (v 0-a) v,?_⟩
    change edges (n:=w.length+1) _ = _
    rw [edges,show (1:Fin (w.length+2)) = (0:Fin (w.length+1)).succ from rfl,
      Fin.cases_zero,Fin.cases_succ,sub_sub_cancel]
    simp only [Function.comp_def,Fin.cases_succ,p]

def signedRest (f : Word G → A) : Word G → A
  | [] => 0
  | [_] => f []
  | a::b::w => f ((a+b)::w) - signedRest (fun z => f (a::z)) (b::w)

def signed (f : Word G → A) (w : Word G) :=
  if w.isEmpty then 0 else f w.tail - signedRest f w

lemma tail_face (i : Fin (n+1)) :
    i.succ.succAbove ∘ Fin.succ = Fin.succ ∘ i.succAbove := by
  funext a
  apply Fin.ext
  unfold Fin.succAbove
  simp only [Function.comp_apply]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

lemma zero_face (i : Fin (n+1)) : i.succ.succAbove 0 = 0 := by simp

lemma signed_rest (f : Word G → A) (v : Fin (n+2) → G) :
    signedRest f (edges v) =
      ∑ i : Fin (n+1), (-1:A)^i.val * f (edges (v ∘ i.succ.succAbove)) := by
  induction n generalizing f with
  | zero => simp [edges,signedRest]
  | succ n ih =>
    rw [Fin.sum_univ_succ,edges,edges,signedRest]
    have e : edges (v ∘ (0:Fin (n+2)).succ.succAbove) =
        ((v 1 - v 0) + ((v ∘ Fin.succ) 1 - (v ∘ Fin.succ) 0)) ::
          edges ((v ∘ Fin.succ) ∘ Fin.succ) := by
      rw [edges]
      congr 1
      · change v (1:Fin (n+2)).succ - v 0 = _ + (v (1:Fin (n+2)).succ - v 1)
        abel
    rw [e,Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg]
    congr 1
    have q := ih (fun z => f ((v 1-v 0)::z)) (v ∘ Fin.succ)
    rw [edges] at q
    rw [q,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [edges,Fin.val_succ,pow_succ,mul_neg_one,neg_mul]
    have u : i.succ.succ.succAbove 1 = 1 := Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
    simp only [Function.comp_assoc,tail_face,Function.comp_apply,zero_face,u]

lemma signed_eq (f : Word G → A) (v : Fin (n+2) → G) :
    signed f (edges v) =
      ∑ i : Fin (n+2), (-1:A)^i.val * f (edges (v ∘ i.succAbove)) := by
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [signed,signed_rest,edges]
  simp [pow_succ,sum_neg_distrib,sub_eq_add_neg]

end CyclicBar.Geo
