module

public import Proofs.Witnesses

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter

variable {G : Type} [Group G]

def Farber {G : Type} [Group G] (V : ℕ → Subgroup G) :=
  V 0 = ⊤ ∧ Antitone V ∧ (∀ n, (V n).FiniteIndex) ∧
    ∀ x : G, x ≠ 1 → ∃ n, ∀ m ≥ n, ∀ g : G, g*x*g⁻¹ ∉ V m


def cuts (W : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => cuts W n ⊓ W n

lemma cuts_mono (W : ℕ → Subgroup G) : Antitone (cuts W) :=
  antitone_nat_of_succ_le fun i => by rw [cuts]; exact inf_le_left

lemma cuts_index (W : ℕ → Subgroup G) [∀ n, (W n).FiniteIndex] (i : ℕ) :
    (cuts W i).FiniteIndex := by
  induction i with
  | zero => rw [cuts]; infer_instance
  | succ i ih => rw [cuts]; infer_instance

lemma cuts_normal (W : ℕ → Subgroup G) [∀ n, (W n).Normal] (i : ℕ) :
    (cuts W i).Normal := by
  induction i with
  | zero => rw [cuts]; infer_instance
  | succ i ih =>
    rw [cuts]
    exact ⟨fun _ h _ => ⟨ih.conj_mem _ h.1 _,Subgroup.Normal.conj_mem
      (inferInstance : (W i).Normal) _ h.2 _⟩⟩

lemma cuts_farber (W : ℕ → Subgroup G) [∀ n, (W n).FiniteIndex] [∀ n, (W n).Normal]
    (h : ∀ x : G, x ≠ 1 → ∃ n, x ∉ W n) : Farber (cuts W) := by
  refine ⟨rfl,cuts_mono _,cuts_index _,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := h x hx
  refine ⟨n+1,?_⟩
  intro m hm g hg
  have he := (cuts_normal W m).conj_mem _ hg g⁻¹
  simp [mul_assoc] at he
  have hh := cuts_mono W hm he
  rw [cuts] at hh
  exact hn hh.2

lemma cuts_fixed {ι : Type} (u : Filter ι) (V : ℕ → Subgroup G) (f : ι → G → G)
    (h : ∀ n, ∀ᶠ i in u, ∀ x, f i x ∈ V n ↔ x ∈ V n) (n : ℕ) :
    ∀ᶠ i in u, ∀ x, f i x ∈ cuts V n ↔ x ∈ cuts V n := by
  induction n with
  | zero => exact Eventually.of_forall (by simp [cuts])
  | succ n ih =>
    filter_upwards [ih,h n] with i hi he x
    simp only [cuts,Subgroup.mem_inf,hi,he]

lemma cuts_stable {X : Type} (V : ℕ → Subgroup G) (f : X → G → G)
    (h : ∀ n, ∀ i x, x ∈ V n → f i x ∈ V n) (n : ℕ) :
    ∀ i x, x ∈ cuts V n → f i x ∈ cuts V n := by
  induction n with
  | zero => simp [cuts]
  | succ n ih =>
    rw [cuts]
    exact fun i x hx => ⟨ih _ _ hx.1,h n _ _ hx.2⟩

end ProfiniteFibres.Tower
