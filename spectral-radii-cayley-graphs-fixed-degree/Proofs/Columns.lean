module
public import Proofs.Marking
@[expose] public section
open List Function
namespace SpectralRadii
noncomputable section

def place (i : Color) : Letter := (2 : Letter) ^ i.val

theorem place_inj : Injective place := by
  have h : ∀ i j : Color, place i = place j → i = j := by decide
  exact fun _ _ => h _ _

theorem place_ne (i : Color) : place i ≠ 32 := by
  exact (by decide : ∀ j, place j ≠ 32) i

/-- Only differences from the toggle at position 32 matter here. -/
theorem diff_ne (a b c : Color) : place a - 32 + place b ≠ place c :=
  (by decide : ∀ i j k, place i - 32 + place j ≠ place k) a b c

theorem diff_toggle (a b : Color) : place a - 32 + place b ≠ 32 :=
  (by decide : ∀ i j, place i - 32 + place j ≠ 32) a b

def slots (j : Letter) : Color ↪ Letter where
  toFun i := place i - j
  inj' _ _ h := place_inj (sub_left_inj.mp h)

theorem no_move (j : Letter) : motion (slots j) (32-j) = 1 := by
  have h : 32-j ∉ Set.range (slots j) := by
    rintro ⟨i,hi⟩
    exact place_ne i (sub_left_inj.mp hi)
  simp [motion,h]

def columns (cyclic : Bool) : Columns Base where
  allowed := if cyclic then Set.univ else insert 32 (Set.range place)
  s j := motion (slots (if cyclic then j else 0))
  u j := 32 - (if cyclic then j else 0)
  idle _ := no_move _
  tree _ := marked_tree _

@[simp] theorem column_zero (cyclic : Bool) :
    (columns cyclic).s 0 = motion (slots 0) := by cases cyclic <;> rfl

@[simp] theorem toggle_zero (cyclic : Bool) : (columns cyclic).u 0 = 32 := by
  cases cyclic <;> rfl

@[simp] theorem slot_zero (i : Color) : slots 0 i = place i := sub_zero _

theorem isolated (cyclic : Bool) (a : List Color) (ha : a.IsChain (· ≠ ·)) :
    (columns cyclic).Isolated (a.map (slots 0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · cases cyclic <;> simp [columns]
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    cases cyclic <;> simp [columns]
  · rw [column_zero]; exact color_reduced _ _ ha
  intro j
  cases cyclic with
  | false => exact .inl ⟨rfl,rfl⟩
  | true =>
    by_cases hj : j = 0
    · subst j; exact .inl ⟨rfl,rfl⟩
    right
    rw [toggle_zero]
    change (motion (slots j) 32 = 1 ∧ 32 ≠ (32:Letter) - j) ∨
      ∀ i ∈ a.map (slots 0), motion (slots j) i = 1 ∧ i ≠ 32 - j
    by_cases hm : (32:Letter) ∈ Set.range (slots j)
    · right
      obtain ⟨i,hi⟩ := hm
      change place i - j = 32 at hi
      have ej : j = place i - 32 := by rw [← hi,sub_sub_cancel]
      subst j
      intro t ht
      obtain ⟨b,_,rfl⟩ := mem_map.mp ht
      rw [slot_zero]
      have h : place b ∉ Set.range (slots (place i - 32)) := by
        rintro ⟨c,hc⟩
        exact diff_ne i b c (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hc).symm)
      refine ⟨by simp [motion,h],?_⟩
      intro he
      exact diff_toggle i b (by rw [add_comm]; exact (eq_sub_iff_add_eq.mp he))
    · left
      exact ⟨by simp [motion,hm],by simp [eq_sub_iff_add_eq,hj]⟩

end
end SpectralRadii
