module

public import Proofs.Inventory
public import Proofs.Transport

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
variable {Q : Type} [Group Q] {p : ℕ} [hp : Fact p.Prime]

/-- Independently decorate the orbits of each free factor of a finite normal
cover. At least one factor has both a chosen and an unchosen component. -/
structure Sheet (B : ι → Type) [∀ i, Group (B i)] (p : ℕ) (Q : Type) [Group Q] where
  π : CoprodI B →* Q
  onto : Function.Surjective π
  d : ∀ i, Decoration (B i) Q p
  agrees : ∀ i, (d i).proj = π.comp CoprodI.of
  mixed : ∃ i x y, (d i).orbit x ∈ (d i).chosen ∧ (d i).orbit y ∉ (d i).chosen

namespace Sheet

variable (s : Sheet B p Q)

def action : Motion (CoprodI B) (Q × ZMod p) :=
  CoprodI.lift fun i => (s.d i).lift

omit hp in
lemma restrict (i : ι) : s.action.comp (CoprodI.of : B i →* _) = (s.d i).lift :=
  CoprodI.lift_comp_of _ _

lemma factor {i : ι} (g : B i) (x : Q) (z : ZMod p) :
    s.action (CoprodI.of g) (x,z) =
      ((s.d i).proj g*x,(s.d i).voltage g x + z) :=
  DFunLike.congr_fun (congrArg (fun f : Motion (B i) _ => f g) (s.restrict i)) _

lemma shifts (g : CoprodI B) (x : Q) :
    ∃ a : ZMod p, ∀ z, s.action g (x,z) = (s.π g*x,a+z) := by
  induction g using CoprodI.induction_on generalizing x with
  | one => exact ⟨0, by simp⟩
  | of i b => exact ⟨(s.d i).voltage b x, fun z => by rw [factor, s.agrees]; rfl⟩
  | mul g h hg hh =>
    obtain ⟨a,ha⟩ := hg (s.π h*x)
    obtain ⟨b,hb⟩ := hh x
    exact ⟨a+b, fun z => by simp [hb,ha,mul_assoc,add_assoc]⟩

lemma all_reached (u v : Q × ZMod p) : ∃ g, s.action g u = v := by
  obtain ⟨i,x,_,hx,_⟩ := s.mixed
  obtain ⟨y,z⟩ := u
  obtain ⟨w,t⟩ := v
  obtain ⟨g,hg⟩ := s.onto (x*y⁻¹)
  obtain ⟨h,hh⟩ := s.onto (w*x⁻¹)
  obtain ⟨a,ha⟩ := s.shifts g y
  obtain ⟨b,hb⟩ := s.shifts h x
  obtain ⟨c,hc,hc'⟩ := (s.d i).translations hx ((t-b)-(a+z))
  refine ⟨h*(CoprodI.of c*g), ?_⟩
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply, ha,hg, inv_mul_cancel_right,
    s.factor, hc, one_mul,hc',sub_add_cancel,hb,hh,inv_mul_cancel_right,add_sub_cancel]

def stabilizer := fix s.action (1,0)

lemma contained : s.stabilizer ≤ s.π.ker := by
  intro g hg
  change s.action g (1,0) = (1,0) at hg
  obtain ⟨a,ha⟩ := s.shifts g 1
  simpa [MonoidHom.mem_ker, ha] using congrArg Prod.fst hg

def transitive : Respects (cosets s.stabilizer) s.action :=
  cosetEquiv _ _ (s.all_reached _)

lemma not_normal : ¬ s.stabilizer.Normal := by
  intro h
  obtain ⟨i,x,y,hx,hy⟩ := s.mixed
  obtain ⟨c,hc,hc'⟩ := (s.d i).translations hx 1
  let g : CoprodI B := CoprodI.of c
  have hf : s.action g (y,0) = (y,0) := by simp [g,s.factor,hc,(s.d i).zero c y hy]
  obtain ⟨w,hw⟩ := s.all_reached (1,0) (y,0)
  have he : w⁻¹*g*w ∈ s.stabilizer := by
    change s.action (w⁻¹*g*w) (1,0) = (1,0)
    simp [hw,hf]
    all_goals exact (by rw [← hw]; simp)
  obtain ⟨v,hv⟩ := s.all_reached (1,0) (x,0)
  have he' : v⁻¹*g*v ∈ s.stabilizer := by
    convert h.conj_mem _ he (v⁻¹*w) using 1
    group
  change s.action (v⁻¹*g*v) (1,0) = (1,0) at he'
  have := congrArg (s.action v) he'
  simp only [map_mul,Equiv.Perm.mul_apply,hv,map_inv] at this
  simp [g,s.factor,hc,hc'] at this

lemma relative [Finite Q] : s.stabilizer.relIndex s.π.ker = p := by
  have h : s.stabilizer.index = Nat.card Q * p := by
    rw [Subgroup.index,Nat.card_congr s.transitive.e,Nat.card_prod,Nat.card_zmod]
  have hk : s.π.ker.index = Nat.card Q :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective s.π s.onto).toEquiv
  have he := Subgroup.relIndex_mul_index s.contained
  rw [hk,h,mul_comm (Nat.card Q)] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

end Sheet

end NonNormalTower
