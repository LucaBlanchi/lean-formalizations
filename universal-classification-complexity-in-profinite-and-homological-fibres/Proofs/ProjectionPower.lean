module

public import Proofs.PowerProperty
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}

variable {D : Type} [CommGroup D] {r : ℕ}

lemma Power.retract (h : Power D M r) (s : A →* D) (p : D →* A) (he : ∀ x, p (s x) = x) :
    Power A M r := by
  intro n f hf
  obtain ⟨hm,hv⟩ := h n _ (hf.restr p)
  have e : res s (res p f) = f := by rw [res_res,show p ∘ s = id from funext he,res_id]
  refine ⟨?_,fun hn => e ▸ (hv hn).restr s⟩
  intro m
  have hh := (hm m).restr s
  rw [map_sub,map_nsmul,e,raised,res_res,show (powMonoidHom (α:=D) m) ∘ s =
    s ∘ (powMonoidHom (α:=A) m) from funext fun a => (map_pow s a m).symm,← res_res,e] at hh
  exact hh

lemma lifted_coordinate (p : A →* Axis) : ∃ f : Axis →* A, ∃ g : A →* Axis,
    ∀ x, p (f (g x)) = p x := by
  by_cases hn : ∀ x, p x = 1
  · exact ⟨1,1,fun x => (hn _).trans (hn x).symm⟩
  have : IsCyclic Axis := ⟨Multiplicative.ofAdd 1,fun x =>
    ⟨x.toAdd,by apply Multiplicative.toAdd.injective; simp⟩⟩
  obtain ⟨w,hw⟩ := IsCyclic.exists_generator (α:=p.range)
  obtain ⟨v,hv⟩ := p.rangeRestrict_surjective w
  let f := zpowersHom A v
  have hf : Function.Injective (p.comp f) := by
    have hu : p v ≠ 1 := by
      intro he
      apply hn
      intro x
      obtain ⟨k,hk⟩ := hw (p.rangeRestrict x)
      rw [← hv] at hk
      have hh := congrArg Subtype.val hk
      change p v ^ k = p x at hh
      rwa [he,one_zpow,eq_comm] at hh
    intro x y he
    have hne : (p v).toAdd ≠ 0 := fun h => hu (Multiplicative.toAdd.injective h)
    change p (v^x.toAdd) = p (v^y.toAdd) at he
    rw [map_zpow,map_zpow] at he
    apply Multiplicative.toAdd.injective
    apply mul_right_cancel₀ hne
    simpa using congrArg Multiplicative.toAdd he
  have hx (x : A) : ∃ z, p (f z) = p x := by
    obtain ⟨k,hk⟩ := hw (p.rangeRestrict x)
    dsimp only at hk
    rw [← hv,← map_zpow] at hk
    exact ⟨.ofAdd k,congrArg Subtype.val hk⟩
  choose g hg using hx
  let u : A →* Axis := {
    toFun := g
    map_one' := hf ((hg _).trans ((map_one p).trans (map_one (p.comp f)).symm))
    map_mul' := fun x y => hf (by simp [hg]) }
  exact ⟨f,u,hg⟩

lemma kernel_test (p : A →* Axis) (h : Power p.ker M r) : Power A M (r+1) := by
  obtain ⟨f,g,he⟩ := lifted_coordinate p
  let a : A →* p.ker := ((MonoidHom.id A) / (f.comp g)).codRestrict _ (by
    intro x; simp [MonoidHom.mem_ker,he])
  let s := g.prod a
  let b := (f.comp  (MonoidHom.fst Axis p.ker)) *
    p.ker.subtype.comp (MonoidHom.snd Axis p.ker)
  apply (product_power h).retract s b
  intro x; change f (g x) * (x / f (g x)) = x; rw [mul_comm,div_mul_cancel]

lemma coordinates (L : List (A →* Axis))
    (h : ∀ x, (∀ p ∈ L, p x = 1) → x = 1) : Power A M L.length := by
  induction m : L.length generalizing A L with
  | zero =>
    rw [List.length_eq_zero_iff.mp m] at h
    have : Subsingleton A := ⟨fun x y => (h x (by simp)).trans (h y (by simp)).symm⟩
    exact point_power
  | succ n ih =>
    rcases L with _ | ⟨p,l⟩
    · simp at m
    simp at m
    subst n
    apply kernel_test p
    have he : Power p.ker M (l.map (fun (q : A →* Axis) => q.comp p.ker.subtype)).length := by
      rw [List.length_map]
      apply ih (l.map (fun q => q.comp p.ker.subtype)) _ (by simp)
      intro x hx
      apply Subtype.ext
      apply h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact x.property
      exact hx (q.comp p.ker.subtype) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    simpa using he

end ProfiniteFibres.Ordinary
