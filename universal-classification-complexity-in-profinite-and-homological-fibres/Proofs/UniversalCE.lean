module

public import Mathlib.Computability.RE
public import Mathlib.Computability.Primrec.List

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
def Universal (E : ℕ → ℕ → Prop) :=
  Equivalence E ∧ REPred (fun p : ℕ × ℕ => E p.1 p.2) ∧
  ∀ D : ℕ → ℕ → Prop, Equivalence D → REPred (fun p : ℕ × ℕ => D p.1 p.2) →
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i j, D i j ↔ E (f i) (f j)

open Nat.Partrec Nat.Partrec.Code Denumerable Encodable
variable {E : ℕ → ℕ → Prop}

lemma interpreter (h : REPred (fun p : ℕ × ℕ => E p.1 p.2)) :
    ∃ c : Code, ∀ i j, E i j ↔ ∃ k, (evaln k c (Nat.pair i j)).isSome = true := by
  let f (n : ℕ) := Part.assert (E n.unpair.1 n.unpair.2) fun _ => Part.some 0
  have hp : Partrec f := by
    have h' := (show Partrec (fun p : ℕ × ℕ => Part.assert (E p.1 p.2) fun _ =>
      Part.some ()) from h).comp Primrec.unpair.to_comp
    apply (h'.map (Computable.const 0).to₂).of_eq
    intro n
    exact Part.ext fun _ => by simp [f,eq_comm]
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨c,fun i j => ?_⟩
  have hd : E i j ↔ (eval c (Nat.pair i j)).Dom := by rw [hc,Part.dom_iff_mem]; simp [f,Nat.unpair_pair]
  rw [hd,eval_eq_rfindOpt,Nat.rfindOpt_dom]
  simp [Option.isSome_iff_exists]

lemma witness (h : REPred (fun p : ℕ × ℕ => E p.1 p.2)) :
    ∃ f : ℕ × ℕ × ℕ → ℕ, Primrec f ∧ ∀ i j, E i j ↔ ∃ k, f (k,i,j) = 0 := by
  obtain ⟨c,hc⟩ := interpreter h
  let f (p : ℕ × ℕ × ℕ) := (evaln p.1 c (Nat.pair p.2.1 p.2.2)).isSome
  have hf : Primrec f := Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.fst.pair (.const c)).pair
      (Primrec₂.natPair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))))
  refine ⟨fun p => bif f p then 0 else 1,hf.cond (.const _) (.const _),fun i j => ?_⟩
  rw [hc i j]
  exact exists_congr fun k => by dsimp only [f]; cases (evaln k c (Nat.pair i j)).isSome <;> decide

abbrev PathCode := List (ℕ × ℕ)

def move (x : ℕ) (p : ℕ × ℕ) :=
  bif (evaln p.1 (ofNat Code x.unpair.1) (Nat.pair x.unpair.2 p.2)).isSome then
    Nat.pair x.unpair.1 p.2 else x

lemma pr_move : Primrec₂ move := by
  have h : Primrec (fun x : ℕ × ℕ × ℕ => x.1.unpair) := Primrec.unpair.comp .fst
  exact Primrec.cond (Primrec.option_isSome.comp (primrec_evaln.comp
    (((Primrec.fst.comp .snd).pair ((Primrec.ofNat Code).comp (Primrec.fst.comp h))).pair
      (Primrec₂.natPair.comp (Primrec.snd.comp h) (Primrec.snd.comp .snd)))))
    (Primrec₂.natPair.comp (Primrec.fst.comp h) (Primrec.snd.comp .snd)) .fst

def walk (x : ℕ) (p : PathCode) := p.foldl move x

lemma pr_walk : Primrec₂ walk :=
  Primrec.list_foldl (h := fun _ p => move p.1 p.2) Primrec.snd Primrec.fst
    (pr_move.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

def route (x y : ℕ) := ∃ p, walk x p = y

lemma route.trans {x y z} (h : route x y) (k : route y z) : route x z := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := k
  exact ⟨p++q,by simp [walk]⟩

def ce (x y : ℕ) := route x y ∧ route y x

lemma ce_equiv : Equivalence ce :=
  ⟨fun _ => ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩,fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

end ProfiniteFibres.Machine
