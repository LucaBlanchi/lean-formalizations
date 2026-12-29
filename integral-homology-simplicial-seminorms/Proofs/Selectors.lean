module

public import Proofs.CosetDerivative

@[expose] public section

namespace ZeroSeminorm.Cut.Derivative

open Filter
open scoped Classical
noncomputable section

variable {H G : Type} [Group H] [Group G] {e : H →* G} {S : Subgroup H}
  (d : Derivative e S)

theorem unit (z : G) : d.D 1 z = 0 := by
  simpa using d.on_e 1 z

theorem untouched {x z : G} (h : x⁻¹*z ∉ e.range) (a : H) :
    d.D (x*e a) z = d.D x z := by
  have hn : (e a)⁻¹*(x⁻¹*z) ∉ S.map e := by
    rintro ⟨b,_,hb⟩
    exact h ⟨a*b,by rw [map_mul,hb,mul_inv_cancel_left]⟩
  have ht : x⁻¹*z ∉ S.map e := by
    rintro ⟨b,_,hb⟩
    exact h ⟨b,hb⟩
  rw [d.cocycle,d.on_e]
  simp [flag,hn,ht]

theorem finite (x : G) :
    ∀ᶠ c : G ⧸ e.range in cofinite, ∀ z : G, (↑z : G ⧸ e.range) = c → d.D x z = 0 := by
  revert x
  apply d.generated
  · exact Eventually.of_forall fun _ _ _ => d.unit _
  · intro x hx a
    have h : ∀ᶠ c : G ⧸ e.range in cofinite, c ≠ ↑x := by
      rw [eventually_iff,mem_cofinite]
      simp
    filter_upwards [h,hx] with c hc hi
    intro z hz
    have hn : x⁻¹*z ∉ e.range := fun he => hc (hz.symm.trans (QuotientGroup.eq.mpr he).symm)
    rw [d.untouched hn,hi z hz]
  · intro x hx y hy
    filter_upwards [hx] with c hc
    intro z hz
    rw [d.cocycle,hy,hc _ hz,Pi.zero_apply,zero_add]

theorem value (x : G) :
    ∃ a : H, ∀ z : G, z ∈ e.range → d.D x z = d.D (e a) z := by
  revert x
  apply d.generated
  · exact ⟨1,by simp⟩
  · intro x hx a
    by_cases h : x ∈ e.range
    · obtain ⟨b,rfl⟩ := h
      exact ⟨b*a,by simp⟩
    obtain ⟨b,hb⟩ := hx
    refine ⟨b,fun z hz => ?_⟩
    have hn : x⁻¹*z ∉ e.range := fun he => h (by
      have hh := e.range.mul_mem hz (e.range.inv_mem he)
      simpa using hh)
    rw [d.untouched hn,hb _ hz]
  · intro x hx y hy
    obtain ⟨a,ha⟩ := hx
    exact ⟨a,fun z hz => by rw [d.cocycle,hy,Pi.zero_apply,add_zero,ha _ hz]⟩

def good (x : G) (a : H) : Prop :=
  (∀ b, x = e b → a = b) ∧ ∀ z : G, z ∈ e.range → d.D x z = d.D (e a) z

theorem exists_good (x : G) : ∃ a, d.good x a := by
  by_cases h : x ∈ e.range
  · obtain ⟨a,rfl⟩ := h
    exact ⟨a,fun _ e' => d.inj e',fun _ _ => rfl⟩
  obtain ⟨a,ha⟩ := d.value x
  exact ⟨a,fun b hb => (h ⟨b,hb.symm⟩).elim,ha⟩

theorem move {x : G} {a : H} (hx : d.good x a) (b : H) : d.good (e b*x) (b*a) := by
  constructor
  · intro t h
    have he : x = e (b⁻¹*t) := by rw [map_mul,map_inv,←h,inv_mul_cancel_left]
    rw [hx.1 _ he,mul_inv_cancel_left]
  · intro z hz
    rw [map_mul,d.cocycle,d.cocycle,hx.2 _ (e.range.mul_mem
      (e.range.inv_mem ⟨_,rfl⟩) hz)]

def anchor (x : G) : G := (Quotient.out (↑x⁻¹ : G ⧸ e.range))⁻¹

theorem anchor_mul (x : G) (a : H) : anchor (e:=e) (e a*x) = anchor (e:=e) x := by
  have he : (↑(e a*x)⁻¹ : G ⧸ e.range) = ↑x⁻¹ := by
    rw [QuotientGroup.eq,inv_inv,mul_inv_cancel_right]
    exact ⟨a,rfl⟩
  unfold anchor
  rw [he]

theorem exists_base (e : H →* G) (x : G) : ∃ a, x = e a * anchor (e:=e) x := by
  have h := (QuotientGroup.out_eq' (↑x⁻¹ : G ⧸ e.range)).symm
  rw [QuotientGroup.eq,inv_inv] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,by rw [ha];exact (mul_inv_cancel_right _ _).symm⟩

def base (e : H →* G) (x : G) := (exists_base e x).choose

include d in
theorem base_mul (x : G) (a : H) : base e (e a*x) = a * base e x := by
  apply d.inj
  have h : e a*x = e (base e (e a*x)) * anchor (e:=e) (e a*x) := (exists_base e (e a*x)).choose_spec
  rw [anchor_mul] at h
  apply mul_right_cancel (b:=anchor (e:=e) x)
  rw [← h,map_mul,mul_assoc]
  exact congrArg (e a * ·) (exists_base e x).choose_spec

def first (x : G) := (d.exists_good x).choose

def select (x : G) := base e x * d.first (anchor (e:=e) x)

theorem select_good (x : G) : d.good x (d.select x) := by
  have hh := d.move (d.exists_good (anchor (e:=e) x)).choose_spec (base e x)
  rw [show e (base e x) * anchor (e:=e) x = x from (exists_base e x).choose_spec.symm] at hh
  exact hh

theorem select_mul (a : H) (x : G) : d.select (e a*x) = a*d.select x := by
  rw [select,d.base_mul,anchor_mul,mul_assoc]
  rfl

theorem select_e (a : H) : d.select (e a) = a := (d.select_good _).1 _ rfl

theorem same {x y : G} (h : ∀ z ∈ e.range, d.D x z = d.D y z) :
    (d.select x)⁻¹*d.select y ∈ S := by
  have he := h (e (d.select y)) ⟨_,rfl⟩
  rw [(d.select_good x).2 _ ⟨_,rfl⟩,(d.select_good y).2 _ ⟨_,rfl⟩,d.on_e,d.on_e,
    inv_mul_cancel,sub_left_inj] at he
  simp only [flag,Subgroup.one_mem,ite_true,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at he
  obtain ⟨t,ht,he⟩ := he
  rw [← map_inv,← map_mul] at he
  rwa [← d.inj he]

end
end ZeroSeminorm.Cut.Derivative
