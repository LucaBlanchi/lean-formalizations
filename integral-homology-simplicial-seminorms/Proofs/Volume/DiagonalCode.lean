module
public import Proofs.Certificates
public import Mathlib.Computability.Halting
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol


open Words Primrec
open scoped Classical

open Nat.Partrec
def machine (i : ℕ) : Code := (Encodable.decode i.unpair.2).getD default
def out (i : ℕ) := Code.eval (machine i) i
def tag (i : ℕ) := i.unpair.1

theorem reaches {g : ℕ → ℕ} (h : Computable g) (k : ℕ) :
    ∃ i : ℕ, tag i = k ∧ g i ∈ out i := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  refine ⟨Nat.pair k (Encodable.encode c),by simp [tag],?_⟩
  simp [out,machine,hc]

theorem graph : CE (fun a : ℕ × ℕ => a.2 ∈ out a.1) := by
  have pm : Primrec machine := option_getD_default.comp (Primrec.decode.comp (snd.comp unpair))
  have p : Primrec (fun a : (ℕ × ℕ) × ℕ => Code.evaln a.2 (machine a.1.1) a.1.1) :=
    Code.primrec_evaln.comp ((snd.pair (pm.comp (fst.comp fst))).pair (fst.comp fst))
  refine (basic (Primrec.eq.comp p (option_some.comp (snd.comp fst)))).ex.of_iff ?_
  intro a
  rw [out,Code.evaln_complete]
  rfl

lemma search {R : ℕ × ℕ → Prop} (h : CE R) (hex : ∀ i, ∃ d, R (i,d)) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ i, R (i,g i) := by
  obtain ⟨T,_,q,hq,e⟩ := h
  obtain ⟨d,hd⟩ := hex 0
  let _ : Inhabited T := ⟨((e (0,d)).mp hd).choose⟩
  let f (n : ℕ) : ℕ × T := (Encodable.decode n).getD default
  have pf : Primrec f := option_getD_default.comp Primrec.decode
  let P (i n : ℕ) := q ((i,(f n).1),(f n).2)
  have p : PrimrecPred (fun a : ℕ × ℕ => P a.1 a.2) :=
    hq.comp ((fst.pair (fst.comp (pf.comp snd))).pair (snd.comp (pf.comp snd)))
  have ex (i : ℕ) : ∃ n, P i n := by
    obtain ⟨j,hj⟩ := hex i
    obtain ⟨w,hw⟩ := (e _).mp hj
    exact ⟨Encodable.encode (j,w),by simpa [P,f,Encodable.encodek] using hw⟩
  have pc := Computable.find (P:=P) ⟨_,p.decide.to_comp⟩ ex
  exact ⟨_,(fst.comp pf).to_comp.comp pc,fun i =>
    (e _).mpr ⟨(f (Nat.find (ex i))).2,Nat.find_spec (ex i)⟩⟩

end ZeroSeminorm.Vol
