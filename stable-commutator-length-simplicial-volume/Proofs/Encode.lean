module
public import Proofs.Shift
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

def tag (n : ℕ) : ℤ := 2^n
theorem tag_mono : StrictMono tag := pow_right_strictMono₀ (by decide : (1:ℤ) < 2)
theorem no_overlap (i j n : ℕ) (e : -tag n + tag i = tag n + -tag j) :
    i=n ∧ j=n := by
  have pos (k : ℕ) : 0 < tag k := pow_pos (by decide) _
  have suc : tag (n+1) = tag n * 2 := pow_succ _ _
  have a : tag i ≤ tag n := by
    by_cases h : i ≤ n
    · exact tag_mono.monotone h
    · linarith [pos j,tag_mono.monotone (show n+1 ≤ i by omega)]
  have b : tag j ≤ tag n := by
    by_cases h : j ≤ n
    · exact tag_mono.monotone h
    · linarith [pos i,tag_mono.monotone (show n+1 ≤ j by omega)]
  exact ⟨tag_mono.injective (by linarith),tag_mono.injective (by linarith)⟩

theorem isolated {p q A B : U} (ha : Commute (p⁻¹*A) B) (hb : Commute p (q⁻¹*B)) :
    ⁅A,B⁆ = ⁅p,q⁆ := by
  have e1 : A * B * A⁻¹ = p * B * p⁻¹ := by
    calc
      _ = p * (p⁻¹*A * B) * A⁻¹ := by group
      _ = _ := by rw [ha.eq];group
  rw [commutatorElement_def,e1,commutatorElement_def]
  calc
    _ = p*q*((q⁻¹*B)*p⁻¹)*B⁻¹ := by group
    _ = _ := by rw [hb.inv_left.symm.eq];group

variable {a b : ℝ} {T A B : U} {p q : ℕ → U}
theorem retrieve (hs : Separates T (band a b))
    (hp : ∀ i, On (band a b) (p i)) (hq : ∀ i, On (band a b) (q i))
    (hA : Assembled (fun i => cell T (band a b) (tag i))
      (fun i => cn T (tag i) (p i)) A)
    (hB : Assembled (fun i => cell T (band a b) (-tag i))
      (fun i => cn T (-tag i) (q i)) B) (n : ℕ) :
    ⁅cn T (-tag n) A,cn T (tag n) B⁆ = ⁅p n,q n⁆ := by
  have h := series hA (-tag n)
  have k := series hB (tag n)
  have ha := h.omitOne (fun i => (hp i).cn _ _) n
  have hb := k.omitOne (fun i => (hq i).cn _ _) n
  simp only [neg_add_cancel,add_neg_cancel,cn_zero] at ha hb
  apply isolated
  · apply ha.comm k.1
    apply disjoint_iUnion_left.mpr
    intro i
    exact disjoint_iUnion_right.mpr fun j => hs (fun e => i.2 (no_overlap i j n e).1)
  · apply (hp n).comm hb
    apply disjoint_iUnion_right.mpr
    intro j
    have d := hs (show -tag n + tag n ≠ tag n + -tag j.val from
      fun e => j.2 (no_overlap n j n e).2)
    simpa using d

variable {X : Type}
def Enc (F : ℕ → X → U) := ∃ S : Finset (X → U), ∀ n, F n ∈ Subgroup.closure (S : Set (X → U))

theorem Enc.mul {F G : ℕ → X → U} (h : Enc F) (k : Enc G) : Enc (fun n => F n * G n) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨s ∪ t,fun n => ?_⟩
  rw [Finset.coe_union]
  exact Subgroup.mul_mem _ (Subgroup.closure_mono Set.subset_union_left (hs n))
    (Subgroup.closure_mono Set.subset_union_right (ht n))

theorem Enc.pow {F : ℕ → X → U} (h : Enc F) (k : ℕ → ℕ) : Enc (fun n => F n ^ k n) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,fun n => Subgroup.pow_mem _ (hs n) _⟩

theorem enc_comm (hab : a < b) (hu : b < a+1) (p q : ℕ → X → U)
    (hp : ∀ n x, On (band a b) (p n x)) (hq : ∀ n x, On (band a b) (q n x)) :
    Enc (fun n x => ⁅p n x,q n x⁆) := by
  obtain ⟨l,u,hl,hr,hd⟩ := margins hu
  obtain ⟨T,_,hs,_⟩ := shifting hl hab hr hd.le
  choose A hA using fun x => many T a b hs tag tag_mono.injective
    (fun i => p i x) (fun i => hp i x)
  choose B hB using fun x => many T a b hs (fun i => -tag i)
    (by intro i j h;exact tag_mono.injective (neg_injective h))
    (fun i => q i x) (fun i => hq i x)
  let t : X → U := fun _ => T
  let S : Finset (X → U) := {A,B,t}
  let H := Subgroup.closure (S : Set (X → U))
  have ha : A ∈ H := Subgroup.subset_closure (by simp [S])
  have hb : B ∈ H := Subgroup.subset_closure (by simp [S])
  have ht : t ∈ H := Subgroup.subset_closure (by simp [S])
  have mem {C : X → U} (hc : C ∈ H) (r : ℤ) : (fun x => cn T r (C x)) ∈ H := by
    have h := H.zpow_mem ht r
    exact H.mul_mem (H.mul_mem h hc) (H.inv_mem h)
  refine ⟨S,fun n => ?_⟩
  dsimp only
  rw [show (fun x => ⁅p n x,q n x⁆) = fun x => ⁅cn T (-tag n) (A x),cn T (tag n) (B x)⁆ from
    funext fun x => (retrieve hs (fun i => hp i x) (fun i => hq i x) (hA x) (hB x) n).symm]
  have h := mem ha (-tag n)
  have k := mem hb (tag n)
  exact H.mul_mem (H.mul_mem (H.mul_mem h k) (H.inv_mem h)) (H.inv_mem k)

theorem enc_short (hab : a < b) (hu : b < a+1) {F : ℕ → X → U}
    (hF : ∀ n x, On (band a b) (F n x)) : Enc F := by
  obtain ⟨l,u,hl,hr,hd⟩ := margins hu
  choose p q hp hq he using fun n x => local_comm hl hab hr hd.le (hF n x)
  rw [← show (fun n x => ⁅p n x,q n x⁆) = F from funext fun n => funext (he n)]
  exact enc_comm (by linarith) hd p q hp hq

end DiagonalAmalgam.Rot
end
