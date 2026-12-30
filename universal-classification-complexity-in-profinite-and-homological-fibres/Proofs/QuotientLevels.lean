module

public import Proofs.Comparison
public import Proofs.Fine

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

variable {β : B →* MulAut A}

abbrev reduce (β : B →* MulAut A) (m : ℕ) := QuotientGroup.mk' (fibreMod β m)

lemma ambient_reduce (β : B →* MulAut A) (m : ℕ) : Ambient (reduce β m) m :=
  ⟨QuotientGroup.mk_surjective,fun _ => QuotientGroup.eq_one_iff _⟩

def ChangeMod (α β : B →* MulAut A) (m : ℕ) (b : B ≃* B) :=
  ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ fibreMod β m
variable {b : B ≃* B}

def substitute (h : ChangeMod α β m b) : Ext α →* Ext β ⧸ fibreMod β m where
  toFun g := reduce β m (change α β b g)
  map_one' := by rw [show change α β b 1 = 1 from SemidirectProduct.ext rfl (map_one b),map_one]
  map_mul' g h' := by
    rw [← map_mul,← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (h g h')

lemma ambient_substitute (h : ChangeMod α β m b) : Ambient (substitute h) m := by
  constructor
  · intro y; obtain ⟨x,rfl⟩ := (ambient_reduce β m).1 y
    exact ⟨change β α b.symm x,congrArg (reduce β m) (by simp [change])⟩
  intro g; change reduce β m _ = 1 ↔ _
  rw [(ambient_reduce _ _).2,fibreMod_mem,fibreMod_mem]
  simp [change]

lemma change_wide {V : Subgroup (Ext β)} (hV : Wide V N) (h : ChangeMod α β m b)
    (W : Subgroup (Ext β ⧸ fibreMod β m)) (he : V = W.comap (reduce β m)) :
    Wide (W.comap (substitute h)) N := by
  subst V
  constructor
  · intro x hx
    apply hV.1
    rw [fibreMod_mem] at hx ⊢
    exact ⟨by simp [change,hx.1],hx.2⟩
  intro t
  change change α β b (inr t ^ N) ∈ W.comap (reduce β m)
  rw [← map_pow,show change α β b (inr (t^N)) = inr (b t)^N by
    rw [← map_pow,← map_pow]; rfl]
  exact hV.2 _

end ProfiniteFibres.Ordinary
