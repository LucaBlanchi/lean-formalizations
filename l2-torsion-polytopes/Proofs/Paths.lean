module

public import Proofs.Gaps

@[expose] public noncomputable section

namespace FoxPolytopes

open Classical

variable {A H : Type} [Group A] [CommGroup H] [IsMulTorsionFree H] {π : A →* H}

def project (π : A →* H) (p : A × Bool) := (π p.1,p.2)

/-- A negative occurrence at β precedes each positive entry. -/
def pairs (β : H) : List H → List (H × Bool)
  | [] => []
  | v::l => (β,false)::(v,true)::pairs β l

lemma addFresh {F : List A} {g h : A} (hf : Fresh F g) (e : g ≠ h) (e' : g ≠ h⁻¹) :
    Fresh (extend F h) g := by
  refine ⟨hf.1,by simp [extend,hf.2.1,e,e'],?_⟩
  have en : g⁻¹ ≠ h := fun he => e' (by rw [← he,inv_inv])
  simp [extend,hf.2.2,en,e]

namespace Lifts

variable (L : Lifts π)
include L

lemma next (F : List A) (a : A) (β : H) (ha : π a ≠ β) :
    ∃ b, π b = β ∧ Fresh F (a⁻¹*b) := by
  obtain ⟨b,rfl⟩ := L.onto β
  obtain ⟨n,h⟩ := avoid F (fun n => a⁻¹*L.choices b n)
    (fun _ _ h => L.inj b (mul_left_cancel h))
    (fun n => different (π:=π) (by rwa [L.projection]))
  exact ⟨_,L.projection b n,h⟩

lemma bridge (F : List A) (a z : A) (β : H) (ha : π a ≠ β) (he : π a = π z)
    (hne : a ≠ z) :
    ∃ b, π b = β ∧ Fresh F (a⁻¹*b) ∧ Fresh (extend F (a⁻¹*b)) (b⁻¹*z) := by
  obtain ⟨b,rfl⟩ := L.onto β
  obtain ⟨n,_,hn⟩ := Set.infinite_univ.exists_notMem_finite
    ((freshAvoid F (fun n => a⁻¹*L.choices b n) (fun _ _ h => L.inj b (mul_left_cancel h))).union
      (freshAvoid F (fun n => (L.choices b n)⁻¹*z)
        (fun _ _ h => L.inj b (inv_injective (mul_right_cancel h)))))
  let v := L.choices b n
  have hv : π a ≠ π v := by rwa [show π v = _ from L.projection _ _]
  have hv' : π v ≠ π z := he ▸ hv.symm
  refine ⟨v,L.projection _ _,⟨different hv,fun e => hn (.inl (.inl e)),
    fun e => hn (.inl (.inr e))⟩,addFresh ⟨different hv',fun e => hn (.inr (.inl e)),
    fun e => hn (.inr (.inr e))⟩ ?_ ?_⟩
  · intro h
    have e := congrArg π h
    rw [map_mul,map_mul,map_inv,map_inv,← he] at e
    exact different (π:=MonoidHom.id H) hv (e.symm.trans (by simp))
  · intro h
    rw [mul_inv_rev,inv_inv] at h
    exact hne (mul_left_cancel h).symm

lemma close (F : List A) (a z : A) (β : H) (ha : π a ≠ β) (he : π a = π z) :
    ∃ b c, π b = β ∧ π c = π z ∧ safe F (tailGaps a z [(b,false),(c,true)]) := by
  obtain ⟨n,h⟩ := avoid (a⁻¹*z::F) (fun n => (L.choices z n)⁻¹*z)
    (fun _ _ e => L.inj z (inv_injective (mul_right_cancel e))) (L.different_same z)
  let c := L.choices z n
  have hne : a ≠ c := fun e => h.2.1 (List.mem_cons.mpr (.inl (by rw [e])))
  have hc : Fresh F (c⁻¹*z) := ⟨h.1, fun e => h.2.1 (List.mem_cons.mpr (.inr e)),
    fun e => h.2.2 (List.mem_cons.mpr (.inr e))⟩
  obtain ⟨b,hb,hb₁,hb₂⟩ := L.bridge (extend F (c⁻¹*z)) a c β ha
    (he.trans (L.projection z n).symm) hne
  refine ⟨b,c,hb,L.projection _ _,?_⟩
  have ho : safe F [c⁻¹*z,a⁻¹*b,b⁻¹*c] := safe.cons hc (safe.cons hb₁ (safe.single hb₂))
  have ep : (oriented [c⁻¹*z,a⁻¹*b,b⁻¹*c]).Perm (oriented [a⁻¹*b,b⁻¹*c,c⁻¹*z]) :=
    (show (oriented [c⁻¹*z] ++ oriented [a⁻¹*b,b⁻¹*c]).Perm _ from List.perm_append_comm)
  exact ⟨ep.nodup_iff.mp ho.1,List.disjoint_left.mpr fun _ e =>
    List.disjoint_left.mp ho.2 (ep.mem_iff.mpr e)⟩

lemma path (F : List A) (a z : A) (β : H) (ha : π a ≠ β) (hz : π z ≠ β)
    (l : List H) (hl : β ∉ l) :
    ∃ u : List (A × Bool), u.map (project π) = pairs β (l ++ [π z,π z]) ∧
      safe F (tailGaps a z u) := by
  induction l generalizing a F with
  | nil =>
    obtain ⟨b,hb,h₁⟩ := L.next F a β ha
    obtain ⟨c,hc,h₂⟩ := L.next (extend F (a⁻¹*b)) b (π z) (hb ▸ hz.symm)
    obtain ⟨v,w,hv,hw,h₃⟩ := L.close (extend (extend F (a⁻¹*b)) (b⁻¹*c)) c z β
      (hc ▸ hz) hc
    exact ⟨[(b,false),(c,true),(v,false),(w,true)],by simp [project,pairs,hb,hc,hv,hw],
      safe.cons h₁ (safe.cons h₂ h₃)⟩
  | cons p l ih =>
    simp only [List.mem_cons,not_or] at hl
    obtain ⟨hp,hl⟩ := hl
    obtain ⟨b,hb,h₁⟩ := L.next F a β ha
    obtain ⟨c,hc,h₂⟩ := L.next (extend F (a⁻¹*b)) b p (by rwa [hb])
    obtain ⟨u,hu,hs⟩ := ih (extend (extend F (a⁻¹*b)) (b⁻¹*c)) c (by rw [hc]; exact Ne.symm hp) hl
    exact ⟨(b,false)::(c,true)::u,by simp [project,hb,hc,pairs,hu],safe.cons h₁ (safe.cons h₂ hs)⟩

end Lifts

end FoxPolytopes
