module
public import Proofs.RankBound

@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical

theorem attained {θ : ℝ} (h0 : 0 ≤ θ) (half : θ ≤ 1/2) :
    HasRatio (Circle.rule θ).time (Circle.rule θ).light ((1-θ)/2) := by
  let D := Circle.rule θ
  constructor
  · rintro _ ⟨F,hF,rfl⟩
    exact D.cost (Circle.clique_bound h0 half) F hF
  intro c hc
  refine upper_bound (t := D.time) (a := D.light) ?_ c (fun F hF => hc ⟨F,hF,rfl⟩)
  intro n _
  exact ⟨Circle.arc n θ 0,filter_subset _ _,Circle.arc_close h0 (by linarith) n,
    ⟨D.grid (Circle.clique n θ 0)⟩⟩

def outside (s : G) (F : Finset G) : ℝ := (F.filter fun g => s*g ∉ F).card

def boundary (t a : G) (F : Finset G) : ℝ :=
  outside t F + outside t⁻¹ F + outside a F + outside a⁻¹ F

def EdgeCheeger (t a : G) (c : ℝ) :=
  IsGLB {x | ∃ F : Finset G, F.Nonempty ∧ boundary t a F / (4 * F.card) = x} c

theorem partition_edges (s : G) (F : Finset G) : inside s F + outside s F = F.card := by
  unfold inside outside
  rw [← Nat.cast_add,card_filter_add_card_filter_not]

theorem reverse_inside (s : G) (F : Finset G) : inside s F = inside s⁻¹ F := by
  suffices hh : ∀ a : G, inside a F ≤ inside a⁻¹ F from le_antisymm (hh s) (by simpa using hh s⁻¹)
  intro a
  unfold inside
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x => a*x) ?_ (fun _ _ _ _ h => mul_left_cancel h)
  intro x hx
  obtain ⟨m,l⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨l,by simpa using m⟩

theorem edge_iff (t a : G) (c : ℝ) : EdgeCheeger t a c ↔ HasRatio t a c := by
  have he (F : Finset G) (hf : F.Nonempty) : boundary t a F / (4 * F.card) = ratio t a F := by
    have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
    have h : boundary t a F = 4*F.card - 2*(inside t F + inside a F) := by
      unfold boundary
      linarith [partition_edges t F,partition_edges a F,partition_edges t⁻¹ F,partition_edges a⁻¹ F,
        reverse_inside t F,reverse_inside a F]
    rw [h,ratio]; field_simp; ring
  unfold EdgeCheeger HasRatio
  suffices e : {x | ∃ F : Finset G, F.Nonempty ∧ boundary t a F / (4 * F.card) = x} =
      {x | ∃ F : Finset G, F.Nonempty ∧ ratio t a F = x} by rw [e]
  ext x
  constructor
  · rintro ⟨F,hf,rfl⟩; exact ⟨F,hf,(he F hf).symm⟩
  rintro ⟨F,hf,rfl⟩; exact ⟨F,hf,he F hf⟩

theorem realize (c : ℝ) (lo : 1/4 ≤ c) (hi : c ≤ 1/2) :
    ∃ (H : Type) (_ : Group H) (t a : H), Marked t a ∧ EdgeCheeger t a c := by
  let θ := 1-2*c
  let D := Circle.rule θ
  refine ⟨D.group,inferInstance,D.time,D.light,D.marked,(edge_iff ..).mpr ?_⟩
  have he : c = (1-θ)/2 := by dsimp [θ]; ring
  exact he.symm ▸ (attained (θ := θ) (by dsimp [θ]; linarith) (by dsimp [θ]; linarith))

end Cheeger
