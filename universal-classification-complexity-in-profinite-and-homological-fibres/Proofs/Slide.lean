module

public import Proofs.SurfaceBase
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

variable {Y : Type}

def kill (Y : Type) : Piece Y →* FreeGroup Y :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

@[simp] lemma kill_x (i : Y) : kill Y (x i) = FreeGroup.of i := by simp [x,kill]
@[simp] lemma kill_y (i : Y) : kill Y (y i) = 1 := by simp [y,kill]
@[simp] lemma kill_handle (i : Y) : kill Y (handle i) = 1 := by simp [handle]
@[simp] lemma kill_rim (l : List Y) : kill Y (rim l) = 1 := by
  induction l with
  | nil => exact map_one _
  | cons i l ih => simp [rim_cons,ih]

lemma kill_onto (Y : Type) : Function.Surjective (kill Y) := by
  have he : (kill Y).comp (FreeGroup.lift x) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; simp
  exact fun a => ⟨_,DFunLike.congr_fun he a⟩

def slide (i : Y) (r : Piece Y) : Piece Y →* Piece Y :=
  FreeGroup.lift (Sum.elim
    (fun j => if j = i then x i else MulAut.conj (handle i) (x j))
    (fun j => if j = i then handle i * r * y i else MulAut.conj (handle i) (y j)))

@[simp] lemma slide_x (i : Y) (r : Piece Y) : slide i r (x i) = x i := by
  simp [slide,x]

@[simp] lemma slide_y (i : Y) (r : Piece Y) : slide i r (y i) = handle i * r * y i := by
  simp [slide,y]

lemma slide_x' {i j : Y} (h : j ≠ i) (r : Piece Y) :
    slide i r (x j) = MulAut.conj (handle i) (x j) := by simp [slide,x,h]

lemma slide_y' {i j : Y} (h : j ≠ i) (r : Piece Y) :
    slide i r (y j) = MulAut.conj (handle i) (y j) := by simp [slide,y,h]

lemma slide_rim {i : Y} {l : List Y} (h : i ∉ l) (r : Piece Y) :
    slide i r (rim l) = MulAut.conj (handle i) (rim l) := by
  induction l with
  | nil => exact (map_one _).trans (map_one _).symm
  | cons j l ih =>
    rw [List.mem_cons,not_or] at h
    rw [rim_cons,map_mul,map_mul,ih h.2]
    congr 1
    simp only [handle,map_mul,map_inv,slide_x' (Ne.symm h.1),slide_y' (Ne.symm h.1)]

lemma kill_slide (i : Y) (l : List Y) : (kill Y).comp (slide i (rim l)) = kill Y := by
  apply FreeGroup.ext_hom
  rintro (j | j)
  · change kill Y (slide i (rim l) (x j)) = _
    by_cases h : j = i
    · subst j; rw [slide_x]; rfl
    rw [slide_x' h,MulAut.conj_apply,map_mul,map_mul,map_inv,kill_handle,one_mul,inv_one,mul_one]
    rfl
  · change kill Y (slide i (rim l) (y j)) = kill Y (y j)
    by_cases h : j = i
    · subst j; simp
    rw [slide_y' h,MulAut.conj_apply]; simp

lemma slide_onto {i : Y} {l : List Y} (h : i ∉ l) :
    Function.Surjective (slide i (rim l)) := by
  let f := slide i (rim l)
  have hx : x i ∈ f.range := ⟨x i,slide_x i _⟩
  have hy : y i ∈ f.range := by
    refine ⟨(x i)⁻¹ * (rim l)⁻¹ * y i * x i,?_⟩
    unfold f
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,slide_x,slide_y,slide_rim h,MulAut.conj_apply]
    unfold handle
    group
  have hc : handle i ∈ f.range := f.range.mul_mem
    (f.range.mul_mem (f.range.mul_mem hx hy) (f.range.inv_mem hx)) (f.range.inv_mem hy)
  have lift {g : Piece Y} (he : f g = MulAut.conj (handle i) g) : g ∈ f.range := by
    have hh : MulAut.conj (handle i) g ∈ f.range := ⟨g,he⟩
    simpa [MulAut.conj_apply,mul_assoc] using
      f.range.mul_mem (f.range.mul_mem (f.range.inv_mem hc) hh) hc
  intro g
  change g ∈ f.range
  induction g using FreeGroup.induction_on with
  | one => exact f.range.one_mem
  | of j =>
    rcases j with j|j
    · by_cases h' : j = i
      · subst j; exact hx
      exact lift (slide_x' h' _)
    · by_cases h' : j = i
      · subst j; exact hy
      exact lift (slide_y' h' _)
  | inv_of _ h' => exact f.range.inv_mem h'
  | mul _ _ h₁ h₂ => exact f.range.mul_mem h₁ h₂

lemma rotates {i : Y} {l : List Y} (h : i ∉ l) :
    slide i (rim l) (handle i * rim l) = MulAut.conj (x i) (handle i * rim l) := by
  rw [map_mul,slide_rim h,MulAut.conj_apply,MulAut.conj_apply]
  simp only [handle,map_mul,map_inv,slide_x,slide_y]
  group


lemma slide_data {i : Y} {l : List Y} (hl : l.Nodup) (hi : i ∈ l) :
    ∃ (f : Piece Y →* Piece Y) (z : Piece Y), Function.Surjective f ∧
      (kill Y).comp f = kill Y ∧ kill Y z = FreeGroup.of i ∧
      f (rim l) = MulAut.conj z (rim l) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hi
  rw [List.nodup_append,List.nodup_cons] at hl
  have hn : i ∉ b ++ a := by
    rw [List.mem_append,not_or]
    exact ⟨hl.2.1.1,fun h => hl.2.2 _ h i (by simp) rfl⟩
  let f := slide i (rim (b ++ a))
  have hk : (kill Y).comp f = kill Y := kill_slide _ _
  refine ⟨f,f (rim a) * x i * (rim a)⁻¹,slide_onto hn,hk,?_,?_⟩
  · rw [map_mul,map_mul,← MonoidHom.comp_apply,hk]; simp
  have he : rim (a ++ i :: b) = rim a * (handle i * rim (b ++ a)) * (rim a)⁻¹ := by
    rw [rim_append,rim_cons,rim_append]; group
  rw [he,map_mul,map_mul,map_inv]
  have he' : f (handle i * rim (b ++ a)) =
      MulAut.conj (x i) (handle i * rim (b ++ a)) := rotates hn
  rw [he',MulAut.conj_apply,MulAut.conj_apply]
  group

end ProfiniteFibres.Surface
