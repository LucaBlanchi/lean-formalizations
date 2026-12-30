module
public import Proofs.Ordinary.Skew

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]

def edge (c : Edges p R) (i : Roles p) : Bool → Skew (GroupAt p) R
  | false => ⟨circle p i,(c i).1⟩
  | true => ⟨stem p i,(c i).2⟩

lemma relation (i : Roles p) : stem p i * circle p i = circle p i ^ magnitude p i * stem p i := by
  unfold stem circle
  rw [← map_mul,rel,map_mul,map_pow]

lemma skew_rel (c : Edges p R) (h : bd c = 0) (i : Roles p) :
    edge c i true * edge c i false = edge c i false ^ magnitude p i * edge c i true := by
  apply Skew.ext
  · change Skew.fst (edge c i true * edge c i false) = Skew.fst (edge c i false ^ magnitude p i * edge c i true)
    rw [map_mul,map_mul,map_pow]
    exact relation i
  funext z
  rw [Skew.prod,Skew.prod,Skew.pow]
  have e := formula c i (stem p i*z)
  rw [h,Pi.zero_apply, Pi.zero_apply,inv_mul_cancel_left] at e
  change (c i).2 (circle p i*z) + (c i).1 z =
    (∑ j ∈ range (magnitude p i), (c i).1 (circle p i^j*(stem p i*z))) + (c i).2 z
  rw [add_comm, add_comm _ ((c i).2 z)]
  exact sub_eq_zero.mp (show _ - _ = 0 by rw [← sub_sub]; exact e.symm)

def transport (c : Edges p R) (h : bd c = 0) : GroupAt p →* Skew (GroupAt p) R :=
  CoprodI.lift fun i =>
    PresentedGroup.toGroup (f := edge c i) (by
      rintro r (rfl : r = _)
      simp only [map_mul,map_inv,map_pow,FreeGroup.lift_apply_of,skew_rel c h,mul_inv_cancel])

lemma transport_base (c : Edges p R) (h : bd c = 0) (z : GroupAt p) :
    (transport c h z).base = z := by
  have ht : Skew.fst.comp (transport c h) = MonoidHom.id _ := by
    apply CoprodI.ext_hom
    intro i
    apply PresentedGroup.ext
    intro b
    simp only [MonoidHom.comp_apply,transport,CoprodI.lift_of,PresentedGroup.toGroup.of]
    cases b <;> rfl
  exact DFunLike.congr_fun ht z

lemma integrate (c : Edges p R) (h : bd c = 0) : ∃ u, grad u = c := by
  refine ⟨fun z => (transport c h z).cost 1,?_⟩
  funext i
  apply Prod.ext <;> funext z
  · change (transport c h (circle p i*z)).cost 1 - _ = _
    rw [map_mul,Skew.prod,transport_base,mul_one,add_sub_cancel_right]
    rw [circle,transport,CoprodI.lift_of,Mapping.x,PresentedGroup.toGroup.of]; rfl
  · change (transport c h (stem p i*z)).cost 1 - _ = _
    rw [map_mul,Skew.prod,transport_base,mul_one,add_sub_cancel_right]
    rw [stem,transport,CoprodI.lift_of,Mapping.t,PresentedGroup.toGroup.of]; rfl

lemma constant (u : GroupAt p → R) (h : grad u = 0) (z : GroupAt p) : u z = u 1 := by
  let L : Subgroup (GroupAt p) := {
    carrier := {g | ∀ w, u (g*w) = u w}
    one_mem' := fun w => by simp
    mul_mem' := fun {a b} ha hb w => by rw [mul_assoc,ha _,hb _]
    inv_mem' := fun {a} ha w => by simpa using (ha (a⁻¹*w)).symm }
  have le (i : Roles p) : (⊤ : Subgroup (Factors p i)) ≤ L.comap (CoprodI.of (i:=i)) := by
    rw [← PresentedGroup.closure_range_of (rels (magnitude p i)), Subgroup.closure_le]
    rintro _ ⟨b,rfl⟩
    cases b with
    | false => exact fun w => sub_eq_zero.mp (congrFun (congrArg Prod.fst (congrFun h i)) w)
    | true => exact fun w => sub_eq_zero.mp (congrFun (congrArg Prod.snd (congrFun h i)) w)
  have hz : z ∈ L := by
    induction z using CoprodI.induction_on with
    | one => exact L.one_mem
    | of i b => exact le i (Subgroup.mem_top b)
    | mul a b ha hb => exact L.mul_mem ha hb
  simpa using (show ∀ w, u (z*w) = u w from hz) 1

end NonNormalTower.Ordinary
