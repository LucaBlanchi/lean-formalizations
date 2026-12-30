module

public import Proofs.Antiderivative

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}
variable {f g : Raw (Pair A) M}

def B (A : Type) [CommGroup A] : A →* Pair A := MonoidHom.inr _ _
def P (A : Type) [CommGroup A] : Pair A →* A := MonoidHom.snd _ _

def defect (f : Raw (Pair A) M) := S 1 (H f) - H f
def edge (f : Raw (Pair A) M) := res (B A) (defect f)

lemma Fixed.down (h : Fixed f) : Invariant (res (B A) f) := by
  intro a; change res (a * ·) (res (B A) f) = _
  rw [res_res,show B A ∘ (a * ·) = ((1,a) * ·) ∘ B A from funext (fun x => map_mul (B A) a x),
    ← res_res,h a]

lemma H_eq (h : d f = 0) : d (H f) = f - res (P A) (res (B A) f) := by
  have he := prism stay id f
  rw [h,map_zero,add_zero,res_id] at he
  rw [res_res]
  exact he

lemma cycle_defect (hf : Cycle (n+1) f) :
    Pure (n+1) (defect f) ∧ Fixed (defect f) ∧ d (defect f) = 0 := by
  have hp : Pure (n+1) (H f) := hf.1.step_down _ _
  have hh := hf.2.1.fixed.homotopy
  refine ⟨(hp.res _).sub hp,(hh.shift 1).sub hh,?_⟩
  have hi := ((hf.2.1.restr (B A)).restr (P A))
  rw [defect,map_sub,← S_d,H_eq hf.eq,map_sub,hf.2.1.slide,hi.slide,sub_self]

lemma cycle_edge (hf : Cycle (n+1) f) : Cycle n (edge f) := by
  obtain ⟨hp,hh,he⟩ := cycle_defect hf
  exact ⟨hp.res _,hh.down,show d (res _ _) = 0 by rw [← res_d,he,map_zero]⟩

lemma resolution (hp : Pure (n+1) g) (hg : Fixed g) (he : d g = 0)
    (h : Exact n (res (B A) g)) : ∃ a : Raw (Pair A) M, Pure n a ∧ Fixed a ∧ a [] = 0 ∧ d a = g := by
  obtain ⟨a,ha,hi,ha0,ea⟩ := h
  refine ⟨H g + res (P A) a,(hp.step_down _ _).add (ha.res _),
    hg.homotopy.add (hi.restr _).fixed,?_,?_⟩
  · rw [Pi.add_apply,show H g [] = 0 from rfl,zero_add]; exact ha0
  rw [map_add,H_eq he,← res_d,show d a = _ from ea,sub_add_cancel]

lemma two_tests (hf : Cycle (n+1) f)
    (h : Exact (n+1) (res (B A) f)) (k : Exact n (edge f)) : Exact (n+1) f := by
  obtain ⟨hp,hh,he⟩ := cycle_defect hf
  obtain ⟨a,ha,hi,h0,ea⟩ := resolution hp hh he k
  have hs : Invariant (H f - d (anti a)) := by
    apply (hf.2.1.fixed.homotopy.sub hi.anti.der).total
    rw [map_sub,S_d,sub_eq_sub_iff_sub_eq_sub,← map_sub,anti_eq h0,ea]
    rfl
  have ht : Exact (n+1) (f - res (P A) (res (B A) f)) := by
    have hu : Pure (n+1) (H f - d (anti a)) := (hf.1.step_down _ _).sub ha.integral.d
    exact ⟨_,hu,hs,hu [] (by simp),show d _ = _ by rw [map_sub,dd,sub_zero,H_eq hf.eq]⟩
  simpa using ht.add (h.restr (P A))

end ProfiniteFibres.Ordinary
