module

public import Proofs.CoeffDual
public import Proofs.Chains

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
abbrev Chains (G M : Type) [AddCommGroup M] := List G →₀ M

def leftMost {G : Type} [Group G] : List G → G
  | [] => 1
  | x::_ => x

def simplex {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) (n : ℕ) :
    Raw G (M →+ Chains G M) := fun l =>
  if l.length = n+1 then
    (Finsupp.singleAddHom (Ordinary.Chains.norm l)).comp (ρ (leftMost l)⁻¹)
  else 0

def project {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) (n : ℕ) :=
  Finsupp.liftAddHom (simplex ρ n)

def bd {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M) :
    ℕ → Chains G M →+ Chains G M
  | 0 => 0
  | n+1 => Finsupp.liftAddHom (dx (simplex ρ n))

def push {G D M : Type} [Group G] [Group D] [AddCommGroup M] (p : G →* D) :
    Chains G M →+ Chains D M := Finsupp.liftAddHom fun l => Finsupp.singleAddHom (l.map p)

def Closed {G M : Type} [Group G] [AddCommGroup M] (ρ : Act G M)
    (n : ℕ) (z : Chains G M) := project ρ n z = z ∧ bd ρ n z = 0

def StableChains {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
    (p : G →* D) (u : E →* D) (θ : Act D M) :=
  ∀ n : ℕ, (∀ z : Chains G M, Closed (θ.comp p) n z → Closed θ n (push p z)) ∧
    (∀ y : Chains G M, push p (bd (θ.comp p) (n+1) y) = bd θ (n+1) (push p y)) ∧
    (∀ z : Chains G M, Closed (θ.comp p) n z → (∃ y, bd θ (n+1) y = push p z) →
      ∃ y, bd (θ.comp p) (n+1) y = z) ∧
    (∀ z : Chains E M, Closed (θ.comp u) n z → ∃ w y, Closed (θ.comp p) n w ∧
      bd θ (n+1) y = push u z - push p w)
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}

abbrev applyL (L : N →+ P) : (M →+ N) →+ (M →+ P) :=
  AddMonoidHom.mk' (fun f => L.comp f) (by intro a b; ext; simp)

lemma apply_inter (L : N →+ P) : Inter (dual ρ N) (dual ρ P) (applyL L) :=
  fun _ => rfl

lemma norm_shift (a : G) (l : List G) :
    Ordinary.Chains.norm (l.map (a*·)) = Ordinary.Chains.norm l := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [Ordinary.Chains.norm,List.map_cons,List.map_map,inv_mul_cancel]
    rw [show ((a*b)⁻¹ * ·) ∘ (a * ·) = (b⁻¹ * ·) from funext fun _ => by simp [mul_assoc]]

lemma simplex_reg (ρ : Act G M) (n : ℕ) :
    Reg (MonoidHom.id G) (dual ρ _) (n+1) (simplex ρ n) := by
  refine ⟨fun l hl => ite_eq_right hl,?_,by simp [simplex]⟩
  intro a l
  change simplex ρ n (l.map (a*·)) = (simplex ρ n l).comp (ρ a⁻¹)
  cases l with
  | nil => simp [simplex]; rfl
  | cons b l =>
    simp only [simplex,List.length_map,norm_shift]
    split
    · simp only [List.map_cons,leftMost,mul_inv_rev,map_mul]; rfl
    rfl

open Finsupp
variable {f : Raw G (M →+ N)}

lemma reg_simplex (h : Reg (MonoidHom.id G) (dual ρ N) (n+1) f) :
    post (applyL (liftAddHom f)) (simplex ρ n) = f := by
  funext l
  rw [post_app,simplex]
  split
  next hl =>
    apply AddMonoidHom.ext
    intro x
    change liftAddHom f (single (Ordinary.Chains.norm l) (ρ (leftMost l)⁻¹ x)) = _
    rw [liftAddHom_apply_single]
    cases l with
    | nil => simp at hl
    | cons b l =>
      have he : f ((b::l).map (b⁻¹*·)) = (f (b::l)).comp (ρ (b⁻¹)⁻¹) := h.2.1 b⁻¹ _
      rw [Ordinary.Chains.norm,he,leftMost,inv_inv]
      change f _ ((ρ b * ρ b⁻¹) x) = _
      rw [← map_mul,mul_inv_cancel,map_one]; rfl
  next hl => rw [map_zero,h.1 l hl]

omit [Group G] in
lemma lift_post (L : N →+ P) (f : Raw G (M →+ N)) :
    liftAddHom (post (applyL L) f) = L.comp (liftAddHom f) := by
  apply addHom_ext; intro l x; rw [liftAddHom_apply_single,AddMonoidHom.comp_apply,liftAddHom_apply_single]; rfl

lemma lift_res (p : G →* D) (f : Raw D (M →+ N)) :
    liftAddHom (res p f) = (liftAddHom f).comp (push p) := by
  apply addHom_ext; intro l x
  rw [liftAddHom_apply_single,AddMonoidHom.comp_apply,push,liftAddHom_apply_single,
    singleAddHom_apply,liftAddHom_apply_single]; rfl

end ProfiniteFibres.Ordinary.Twisted
