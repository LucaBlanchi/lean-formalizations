module
public import Proofs.Ordinary
public import Mathlib.Tactic.LinearCombination
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

open List Stacks

abbrev blank : Bits := fun _ => false
abbrev fullBits : Bits := fun _ => true

theorem six_universal (n : ℕ) {H : Type} [Group H] (T : Face → H)
    (ht : ∀ i, T i * T i = 1) :
    ∃ f : sixGroup ((levels n).selection blank) →* H,
      ∀ w : List Face, f (w.map (sixMark ((levels n).selection blank))).prod = (w.map T).prod := by
  apply lift_mark (six_mark _) ht
  intro w hw
  obtain ⟨hd,he⟩ := (six_id _ _ _).mp hw
  obtain ⟨F,hF⟩ := root_lift (fun i => T (some i)) (fun _ => ht _)
  let L (g : Root) := F g * T none * (F g)⁻¹
  have inv (g : Root) : L g * L g = 1 := by
    simp [L,mul_assoc,← mul_assoc (T none) (T none),ht]
  have tr : ((traceAt (projected 0) (key 0) 1 (w.map slot)).map L).prod = 1 := by
    apply erasure_transfer (R := edge (edgeSet n blank)) he
      (fun _ _ hp hn => (hn hp).elim) _ inv
    simp [edge,edgeSet,chooseEdges,blank]
  have calcT (a : List Face) (g : Root) :
      ((traceAt (projected 0) (key 0) g (a.map slot)).map L).prod *
      F (g * disp (projected 0) (a.map slot)) = F g * (a.map T).prod := by
    induction a generalizing g with
    | nil => simp [traceAt,disp]
    | cons i l ih =>
      cases i with
      | none =>
        rw [map_cons,traceAt,ite_eq_left (show slot none = key 0 from rfl),disp_cons,proj_zero,
          one_mul,map_cons,prod_cons,mul_assoc,ih]
        simp [L,mul_assoc]
      | some i =>
        rw [map_cons,traceAt,ite_eq_right (show slot (some i) ≠ key 0 from place_ne i),
          disp_cons,proj_slot,← mul_assoc,ih]
        have e : F (move i) = T (some i) := by simpa using hF [i]
        simp [e,mul_assoc]
  simpa only [one_mul,hd,tr,map_one,mul_one] using (calcT w 1).symm

def turn (i : Face) : Equiv.Perm (Stack Face) := Involutive.toPerm _ (flip_invol i)
abbrev origin : Stack Face := ⟨[],by simp⟩

theorem read_turn {H : Type} [Group H] (r : Face → H) (hr : ∀ i, r i * r i = 1)
    (w : List Face) (z : Stack Face) :
    ((((w.map turn).prod z).val).map r).prod = (w.map r).prod * (z.val.map r).prod := by
  induction w with
  | nil => simp
  | cons i l ih =>
    change ((flip i ((l.map turn).prod z)).val.map r).prod = _
    rw [List.map_cons,List.prod_cons,mul_assoc,← ih]
    generalize (l.map turn).prod z = y
    rcases y with ⟨_|⟨j,l⟩,hy⟩
    · simp [Stacks.flip]
    by_cases h : j = i
    · subst j; simp [Stacks.flip,← mul_assoc,hr]
    · simp [Stacks.flip,h]

/-- On the empty graph the reduced stack is the ordinary free-product word. -/
theorem six_free (n : ℕ) {w r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (he : r*(w⁻¹+r) = 1) :
    Response (sixMark ((levels n).selection blank)) w (6*r) := by
  let S := sixMark ((levels n).selection blank)
  have hm : Mark S := six_mark _
  obtain ⟨F,hF⟩ := six_universal n turn (fun i => Equiv.ext (flip_invol i))
  let p (g : sixGroup ((levels n).selection blank)) := F g⁻¹ origin
  have zero (g) : (p g).val = [] ↔ g = 1 := by
    constructor
    · intro he'
      obtain ⟨l,hl⟩ := hm.word g⁻¹
      have h := read_turn S hm.square l origin
      change (F g⁻¹ origin).val = [] at he'
      rw [← hl] at he'
      change (F (l.map (sixMark _)).prod origin).val = [] at he'
      rw [hF] at he'
      simpa [he',hl,origin] using h.symm
    · rintro rfl; unfold p;rw [inv_one,map_one]; rfl
  have step (g) (i : Face) : p (g*S i) = flip i (p g) := by
    have e : F (S i) = turn i := by simpa [S] using hF [i]
    have ei : (S i)⁻¹ = S i := inv_eq_of_mul_eq_one_right (hm.square _)
    unfold p
    rw [mul_inv_rev,ei,map_mul,e,Equiv.Perm.mul_apply]
    rfl
  refine ⟨fun g => r^(p g).val.length,by simp [(zero 1).mpr rfl],fun _ => pow_pos hr _,
    ⟨1,fun _ => pow_le_one₀ hr.le hu⟩,?_⟩
  intro g
  change adj S _ g = _
  simp only [adj,step]
  have hz := zero g
  generalize p g = a at *
  rcases a with ⟨_|⟨j,l⟩,ha⟩
  · have e := hz.mp rfl
    rw [mass,ite_eq_left e]
    simp only [Stacks.flip,List.head?_nil,reduceCtorEq,length_nil]
    norm_num
  have hn : g ≠ 1 := fun e => List.cons_ne_nil _ _ (hz.mpr e)
  have h (i : Face) : r^(flip i (⟨j::l,ha⟩ : Stack Face)).val.length =
      r^(l.length+2) + (if j = i then r^l.length - r^(l.length+2) else 0) := by
    by_cases hi : j = i <;> simp [Stacks.flip,hi]
  simp only [h,Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mass,ite_eq_right hn,length_cons]
  rw [show Fintype.card Face = 6 by simp [Face,Color],pow_succ,pow_succ]
  norm_num
  linear_combination -(r^l.length) * he

end
end SpectralRadii.Walk
