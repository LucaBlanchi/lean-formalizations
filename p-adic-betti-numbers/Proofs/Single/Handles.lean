module

public import Proofs.FoxRank

public import Proofs.Single.Frame

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]

def handles (ρ : J → Bool → H) : List J → H
  | [] => 1
  | j::l => Power.comm (ρ j true) (ρ j false) * handles ρ l

lemma map_handles {G : Type} [Group G] (t : H →* G) (ρ : J → Bool → H) (l : List J) :
    t (handles ρ l) = handles (fun j b => t (ρ j b)) l := by
  induction l with
  | nil => simp [handles]
  | cons j l ih => simp only [handles,Power.comm,map_mul,map_inv,ih]

lemma handles_congr (ρ τ : J → Bool → H) (l : List J) (h : ∀ j ∈ l, ∀ b, ρ j b = τ j b) :
    handles ρ l = handles τ l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [handles,handles,h j (by simp),h j (by simp),ih (fun a ha => h a (by simp [ha]))]

lemma handles_one (ρ : J → Bool → Lift K H) (l : List J)
    (h : ∀ j ∈ l, ∀ b, (ρ j b).base = 1) : handles ρ l = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [handles,ih (fun a ha => h a (by simp [ha])),mul_one]
    rw [Power.comm,Lift.up_commute _ _ (h j (by simp) _) (h j (by simp) _),mul_inv_cancel_right,mul_inv_cancel]

variable (ρ : J → Bool → H)
def series (d : J → Bool → H → K) := handles fun j b => (⟨ρ j b,d j b⟩ : Lift K H)

lemma empty_series (d : J → Bool → H → K) (l : List J)
    (h : ∀ j ∈ l, ∀ b, d j b = 0) : (series ρ d l).fibre = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have he := ih (fun a ha => h a (by simp [ha]))
    unfold series at *
    ext x; simp [handles,Power.comm,h j (by simp),he]

lemma move (W : Submodule K (H → K)) (l : List J) (hl : l.Nodup)
    (h : ∀ d, (series ρ d l).fibre ∈ W) :
    ∀ j ∈ l, ∀ b, ρ j b ∈ differences W := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have hc : ρ j true ∈ differences W ∧ ρ j false ∈ differences W := by
      apply two_handles
      intro f g
      let d := fun a : J => fun b : Bool => if a = j then if b then f else g else 0
      have he := empty_series ρ d l (fun a ha b => by
        have hne : a ≠ j := by rintro rfl; contradiction
        simp [d,hne])
      have hw := h d
      change ((Power.comm (⟨ρ j true,d j true⟩ : Lift K H) ⟨ρ j false,d j false⟩) *
        series ρ d l).fibre ∈ W at hw
      have hz (x : Lift K H) : (x * series ρ d l).fibre = x.fibre := by
        ext t; simp [he]
      rw [hz] at hw
      simpa only [show d j true = f by simp [d],show d j false = g by simp [d]] using hw
    have hm : Power.comm (ρ j true) (ρ j false) ∈ differences W := by
      unfold Power.comm; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hc.1 hc.2)
        (Subgroup.inv_mem _ hc.1)) (Subgroup.inv_mem _ hc.2)
    have ht (d : J → Bool → H → K) : (series ρ d l).fibre ∈ W := by
      let d' := fun a : J => if a = j then 0 else d a
      have he : series ρ d' l = series ρ d l := by
        apply handles_congr
        intro a ha b
        have hne : a ≠ j := by rintro rfl; contradiction
        simp [d',hne]
      have hw := h d'
      have hs : (series ρ d' (j::l)).fibre =
          translate (Power.comm (ρ j true) (ρ j false)) (series ρ d l).fibre := by
        change ((Power.comm (⟨ρ j true,d' j true⟩ : Lift K H) ⟨ρ j false,d' j false⟩) *
          series ρ d' l).fibre = _
        rw [he]
        ext x; simp [d',Power.comm,translate,mul_assoc]
      rw [hs] at hw
      simpa using W.add_mem (hm (series ρ d l).fibre) hw
    intro a ha b
    rcases List.mem_cons.mp ha with rfl|ha
    · cases b; exact hc.2; exact hc.1
    exact ih hl ht a ha b

end PadicBetti.Single
