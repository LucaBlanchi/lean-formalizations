module

public import Proofs.UniversalCE

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Nat.Partrec Nat.Partrec.Code Denumerable Encodable

lemma ce_re : REPred (fun p : ℕ × ℕ => ce p.1 p.2) := by
  let L := PathCode × PathCode
  let P (p : ℕ × ℕ) (k : ℕ) :=
    walk p.1 (ofNat L k).1 = p.2 ∧ walk p.2 (ofNat L k).2 = p.1
  have he : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => P q.1 q.2) := by
    have hl : Primrec (fun q : (ℕ × ℕ) × ℕ => ofNat L q.2) := (Primrec.ofNat _).comp .snd
    have ha : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.1) := Primrec.fst.comp .fst
    have hb : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Primrec.snd.comp .fst
    exact (Primrec.eq.comp (pr_walk.comp ha (Primrec.fst.comp hl)) hb).and
      (Primrec.eq.comp (pr_walk.comp hb (Primrec.snd.comp hl)) ha)
  let f (p : ℕ × ℕ) (k : ℕ) := if P p k then some () else none
  have hf : Primrec₂ f := Primrec.ite he (.const _) (.const _)
  apply (Partrec.rfindOpt hf.to_comp).dom_re.of_eq
  intro p
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨k,u,hu⟩
    unfold f at hu
    split at hu
    · rename_i h
      exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
    · simp at hu
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    have hp : P p (encode (s,t)) := by
      unfold P L
      rw [ofNat_encode]
      exact ⟨hs,ht⟩
    exact ⟨encode (s,t),(),by rw [show f p (encode (s,t)) = some () from ite_eq_left hp]; simp⟩

lemma ce_universal : Universal ce := by
  refine ⟨ce_equiv,ce_re,fun D e h => ?_⟩
  obtain ⟨c,hc⟩ := interpreter h
  let r := Nat.pair (encode c)
  have step (i j) (h : D i j) : route (r i) (r j) := by
    obtain ⟨k,hk⟩ := (hc i j).mp h
    exact ⟨[(k,j)],by simp [walk,move,r,Nat.unpair_pair,hk]⟩
  have safe (p : PathCode) (i : ℕ) : ∃ j, D i j ∧ walk (r i) p = r j := by
    induction p generalizing i with
    | nil => exact ⟨i,e.refl i,rfl⟩
    | cons t p ih =>
      have hm : ∃ j, D i j ∧ move (r i) t = r j := by
        by_cases ht : (evaln t.1 c (Nat.pair i t.2)).isSome = true
        · exact ⟨t.2,(hc i t.2).mpr ⟨_,ht⟩,by simp [move,r,Nat.unpair_pair,ht]⟩
        · exact ⟨i,e.refl i,by simp [move,r,Nat.unpair_pair,ht]⟩
      obtain ⟨j,hj,he⟩ := hm
      obtain ⟨k,hk,hk'⟩ := ih j
      exact ⟨k,e.trans hj hk,by change walk (move (r i) t) p = _; rwa [he]⟩
  refine ⟨r,Primrec₂.natPair.comp (.const _) .id,fun i j =>
    ⟨fun h => ⟨step i j h,step j i (e.symm h)⟩,?_⟩⟩
  rintro ⟨⟨p,hp⟩,_⟩
  obtain ⟨k,hk,hk'⟩ := safe p i
  have e : j = k := by
    have u := congrArg Nat.unpair (hp.symm.trans hk')
    simpa [r,Nat.unpair_pair] using u
  rwa [e]

end ProfiniteFibres.Machine
