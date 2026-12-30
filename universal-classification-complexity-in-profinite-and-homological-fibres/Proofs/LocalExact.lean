module

public import Proofs.Equations
public import Proofs.ProjectionPower

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G H M : Type} [Group G] [Group H] [AddCommGroup M]
  {n : ℕ} {f g : Raw G M}

open Finsupp (single linearCombination linearCombination_single)

omit [Group G] in
lemma coefficient {N : Type} [AddCommGroup N] (q : M →ₗ[ℤ] N)
    (f : Raw G M) (l : List G) : q (d f l) = d (q ∘ f) l := by
  induction l generalizing f with
  | nil => exact map_zero _
  | cons x l ih =>
    rw [d_cons,map_sub,ih,d_cons]; rfl

abbrev Test (G : Type) := Option (G × List G × Bool)

def row : Test G → (List G →₀ ℤ)
  | none => single [] 1
  | some (a,l,false) => single (l.map (a*·)) 1 - single l 1
  | some (_,l,true) => d (fun x => single x (1:ℤ)) l

def rhs (f : Raw G M) : Test G → M
  | none => 0
  | some (_,_,false) => 0
  | some (_,l,true) => f l

def used : Test G → Finset G
  | none => ∅
  | some (a,l,_) => (a::l).toFinset

lemma row_dx (a : G) (l : List G) : linearCombination ℤ f (row (some (a,l,true))) = d f l := by
  rw [row,coefficient]
  simp [Function.comp_def]

omit [Group G] in
lemma crop_same (h : Pure n f) : crop n f = f := by
  funext l; by_cases h' : l.length = n
  · simp [crop,h']
  simp [crop,h',h _ h']

lemma local_exact [Solves M] (hf : Pure (n+1) f)
    (h : ∀ S : Finset G, ∃ U : Subgroup G, (∀ a ∈ S, a ∈ U) ∧ Exact n (res U.subtype f)) :
    Exact n f := by
  have hh (S : Finset (Test G)) :
      ∃ g : Raw G M, ∀ i ∈ S, linearCombination ℤ g (row i) = rhs f i := by
    obtain ⟨U,hu,g,_,hi,h0,hg⟩ := h (S.biUnion used)
    let p : G → U := fun a => if ha : a ∈ U then ⟨a,ha⟩ else 1
    have e (x) (hx : x ∈ U) : (p x).val = x := by simp [p,hx]
    refine ⟨res p g,?_⟩
    rintro (_|⟨a,l,b⟩) hs
    · simp [row,rhs,res_apply,h0]
    have hm (x) (hx : x ∈ a::l) : x ∈ U :=
      hu x (Finset.mem_biUnion.mpr ⟨some (a,l,b),hs,by simpa [used] using hx⟩)
    have ha := hm a (by simp)
    have hl (x) (hx : x ∈ l) : x ∈ U := hm x (by simp [hx])
    cases b
    · have he : (l.map (a*·)).map p = (l.map p).map (p a * ·) := by
        rw [List.map_map,List.map_map]
        apply List.map_congr_left; intro x hx
        apply Subtype.ext; simp [e _ (U.mul_mem ha (hl _ hx)),e _ ha,e _ (hl _ hx)]
      simp only [row,rhs,map_sub,linearCombination_single,one_zsmul,res_apply,he,sub_eq_zero]
      exact congrFun (hi (p a)) _
    rw [row_dx,← res_d,show d g = _ from hg,rhs,res_apply,res_apply,List.map_map]
    congr 1
    exact List.map_congr_left (l:=l) (g:=id) (fun x hx => e _ (hl _ hx)) |>.trans (List.map_id _)
  obtain ⟨g,hg⟩ := Solves.all row (rhs f) hh
  have h0 := hg none
  simp [row,rhs] at h0
  have he : d g = f := by
    funext l; exact (row_dx (f:=g) 1 l).symm.trans (hg (some (1,l,true)))
  refine ⟨crop n g,pure_crop _ _,?_,by simp [crop,h0],show d _ = _ by rw [crop_d,he,crop_same hf]⟩
  intro a; funext l
  have h := hg (some (a,l,false))
  simp [row,rhs,sub_eq_zero] at h
  simp [pre,crop,h]

end ProfiniteFibres.Ordinary
