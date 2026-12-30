module
public import Proofs.Bands.Splice

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List

universe u v
variable {I : Type v} {G : Type u} [Group G] {d : ℝ} {q : Dual G}

def twice (w : Word I G) := w.flatMap (fun a => [a,a.rev])

lemma eliminate (hd : 0 ≤ d) (hq : QM d q) (L R : Word I G) (F : List (Word I G))
    (v : valid F) (s : ∀ a ∈ L, a.seam = true) (hp : F.flatten ~ twice L ++ R) :
    ∃ T : List (Word I G), valid T ∧ T.flatten ~ R ∧
       sumOn (score q d) T ≤ sumOn (score q d) F + L.length * d := by
  induction L generalizing F with
  | nil => exact ⟨F,v,hp,by simp⟩
  | cons a L ih =>
    obtain ⟨U,hu,hp',h⟩ := splice hd hq F v a (s a mem_cons_self) (twice L ++ R) hp
    obtain ⟨T,ht,t,p⟩ := ih U hu (fun x hx => s x (mem_cons_of_mem _ hx)) hp'
    exact ⟨T,ht,t,by simp only [length_cons,Nat.cast_succ];linarith⟩

lemma on_disk (F : List (Word I G)) (h : ∀ w ∈ F, good w) :
    sumOn (score q d) F = -(F.length:ℝ) * d := by
  induction F with
  | nil => simp [sumOn]
  | cons w F ih =>
    rw [sumOn_cons,ih (fun x hx => h _ (mem_cons_of_mem _ hx))]
    simp only [score,ite_eq_left (h w mem_cons_self),length_cons,Nat.cast_succ]
    ring

lemma off_disk (T : List (Word I G)) (h : ∀ a ∈ T.flatten, a.seam = false) :
    sumOn (score q d) T = sumOn (fun w => q (atom (wt w))) T := by
  unfold sumOn
  congr 1
  apply map_congr_left
  intro w hw
  have he : degree w = 0 := by
    simp only [degree, length_eq_zero_iff, filter_eq_nil_iff]
    intro a ha
    simp [h a (mem_flatten.mpr ⟨w,hw,ha⟩)]
  unfold score
  exact ite_eq_right (by simp [good,he])

def Disks (F : List (Word I G)) := valid F ∧ ∀ w ∈ F, good w

/-- Cut a system of polygons along paired inverse sides, tracking only
the defect consumed. At each untouched disk we save one unit. -/
theorem surface (hd : 0 ≤ d) (hq : QM d q) (L R : Word I G) (F : List (Word I G))
    (v : Disks F) (s : ∀ a ∈ L, a.seam = true) (r : ∀ a ∈ R, a.seam = false)
    (hp : F.flatten ~ twice L ++ R) :
    ∃ T : List (Word I G), valid T ∧ T.flatten ~ R ∧
       sumOn (fun w => q (atom (wt w))) T ≤ ((L.length:ℝ) - F.length) * d := by
  obtain ⟨T,ht,p,e⟩ := eliminate hd hq L R F v.1 s hp
  rw [on_disk F v.2,off_disk T (fun x hx => r x (p.mem_iff.mp hx))] at e
  exact ⟨T,ht,p,by linarith⟩

end DiagonalAmalgam.Bands
