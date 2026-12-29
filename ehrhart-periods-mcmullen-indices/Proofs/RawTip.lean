module

public import Proofs.Tip
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Set Filter
open scoped Topology
variable {ι J : Type} {a D : ℕ}

namespace Cross
variable [Fintype ι] {c : Cone} (S : Cross a c ι)

theorem layer_dim (j : ℕ) : (S.layer j 0).Nonempty ∧ EhrhartCaps.dim (S.layer j 0) = j := by
  let B := box (Fin j) (0:ℝ) 1
  let f : (Fin j → ℝ) →ᵃ[ℝ] Space j ι :=
    { toFun := fun x => push (1/((a:ℝ)+1)) (glue (x,0))
      linear := {
        toFun := fun x => push 0 (glue (x,0))
        map_add' := by
          intro x y; ext t
          rcases t with _|i|k <;> simp
        map_smul' := by
          intro u x; ext t
          rcases t with _|i|k <;> simp }
      map_vadd' := by
        intro x y; ext t
        rcases t with _|i|k <;> simp }
  have hi : Function.Injective f := by
    intro x y h
    ext i
    exact congrFun h (some (.inl i))
  have eq : S.layer j 0 = f '' B := by
    rw [layer_eq,S.zero]
    simp only [neg_zero,add_zero,sub_zero]
    ext x; constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      change y ∘ Sum.inr = (0:ι → ℝ) at hz
      refine ⟨y ∘ Sum.inl,hy,?_⟩
      apply congrArg (push (1/((a:ℝ)+1)))
      ext i
      cases i with
      | inl i => rfl
      | inr i => exact (congrFun hz i).symm
    · rintro ⟨y,hy,rfl⟩
      exact ⟨glue (y,(0:ι → ℝ)),⟨hy,rfl⟩,rfl⟩
  have hb : (interior B).Nonempty := by
    refine ⟨fun _ => 1/2,?_⟩
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ x : Fin j → ℝ in 𝓝 (fun _ => 1/2), ∀ i, 0 ≤ x i ∧ x i ≤ 1
    apply eventually_all.mpr
    intro i
    have he : ContinuousAt (fun x : Fin j → ℝ => x i) (fun _ => 1/2) :=
      (continuous_apply i).continuousAt
    filter_upwards [he.eventually (p:=fun y => 0<y ∧ y<1)
      ((lt_mem_nhds (by norm_num)).and (gt_mem_nhds (by norm_num)))] with x hx
    exact ⟨hx.1.le,hx.2.le⟩
  have hh : affineSpan ℝ B = ⊤ := affineSpan_eq_top_of_nonempty_interior
    (hb.mono (interior_mono (subset_convexHull ℝ B)))
  rw [eq,dim_map f hi,EhrhartCaps.dim,hh,AffineSubspace.direction_top]
  exact ⟨(hb.mono interior_subset).image _,by simp⟩

theorem layer_necessary (j n : ℕ) (h : Meets (S.layer j 0) n) : a+1 ∣ n := by
  obtain ⟨x,hx,hg⟩ := h
  have hz : ((a:ℝ)+1)*x none = 1 := by
    refine affineSpan_induction (p:=fun y => ((a:ℝ)+1)*y none = 1) hx ?_ ?_
    · intro y hy; exact (sub_eq_zero.mp hy.2).symm
    · intro r u v w hu hv hw
      simp only [vsub_eq_sub,vadd_eq_add,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [mul_add,mul_left_comm,mul_sub,hu,hv,hw,sub_self,mul_zero,zero_add]
  obtain ⟨t,ht⟩ := hg none
  change (n:ℝ)*x none = t at ht
  have e : (n:ℝ) = ((a:ℝ)+1)*(t:ℝ) := by rw [←ht,mul_left_comm,hz,mul_one]
  have hdiv : ((a:ℤ)+1) ∣ (n:ℤ) := ⟨t,by exact_mod_cast e⟩
  exact_mod_cast hdiv

theorem raw_tip (ha : 0 < a) (j : ℕ) : Cut.Tip j (a+1) (S.raw j) := by
  refine ⟨_, -(a:ℝ)^2,by have := sq_pos_of_pos (show (0:ℝ)<a by positivity);linarith,
    (S.layer_dim j).1,(S.layer_dim j).2,S.layer_zero j dvd_rfl,S.layer_necessary j,S.cap_eq ha j,?_,?_⟩
  · intro x hx
    change -(a:ℝ)^2 ≤ depth a x - (a:ℝ)^2
    exact neg_le_sub_iff_le_add.mpr (by linarith [S.nn hx.1.2])
  · intro x hx
    change (_ ∧ depth a x = 0) ↔ depth a x - (a:ℝ)^2 = -(a:ℝ)^2
    exact ⟨fun h => by rw [h.2,zero_sub],fun h => ⟨hx.1,by linarith⟩⟩
end Cross

theorem normal_cap [Fintype ι] [DecidableEq ι] (i : ι)
    (hc : 2 ≤ Fintype.card ι) (ha : 0 < a) (hd : a+1 ∣ D)
    (k : Cap) (hk : k.degree + k.cone.rank = Fintype.card ι) :
    ∃ C : Cut ι, C.Regular D ∧ L C.cap = k.count a ∧ Deep C (Pi.single i 1) ∧ Cut.Tip k.degree (a+1) C := by
  obtain ⟨J,inst,⟨S⟩⟩ := cross_exists ha k.cone
  obtain ⟨j,w,gw,hw,hdep⟩ := S.deep_integral k.degree (by omega)
  have he : Fintype.card ι = Fintype.card (Option (Fin k.degree ⊕ J)) := by
    simp [←hk,S.dim,add_assoc]
  obtain ⟨e,ge,ew⟩ := send_unit i (some j) he gw hw
  have hr : (S.raw k.degree).Regular D :=
    ⟨S.cap_poly ha _ hd,S.base_poly _,S.base_nonempty _⟩
  exact ⟨_,hr.place ge Grid.zero,(Cut.count_place _ _ _ ge Grid.zero).trans (S.raw_count _),
    deep_place _ _ _ (ew.symm ▸ hdep),(S.raw_tip ha _).place ge Grid.zero⟩

end EhrhartCaps
