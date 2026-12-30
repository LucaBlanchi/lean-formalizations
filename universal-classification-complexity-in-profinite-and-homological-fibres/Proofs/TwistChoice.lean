module

public import Proofs.TwistAction
public import Proofs.OrbitChoice

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

lemma op_mul (ρ : Act G M) (a b : G) : op ρ (a*b) = (op ρ a).comp (op ρ b) := by
  unfold op; rw [map_mul]; rfl

lemma Triv.same (t : Triv p ρ) (x y : G) (h : p x = p y) : op ρ x = op ρ y := by
  have he := t ⟨x*y⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]⟩
  change ρ (x*y⁻¹) = 1 at he
  unfold op
  have e := congrArg (· * ρ y) he
  rw [← map_mul,inv_mul_cancel_right,one_mul] at e; exact e

def chooseOn (s : D → G) (ρ : Act G M) (F : Mix D G M) : Mix D G M
  | [] => 0
  | a::l => post (op ρ (s a)) (spread s F (a::l))

lemma choose_equi {s : D → G} (hs : ∀ a, p (s a) = a) (t : Triv p ρ)
    (hX : ∀ x, KFixed p (F x)) : Diagonal p ρ (chooseOn s ρ F) := by
  intro g; funext l; rw [diag_app,post_app]
  cases l with
  | nil => rw [List.map_nil,chooseOn,map_zero,map_zero]
  | cons a l =>
    rw [List.map_cons,chooseOn,chooseOn,← post_res]
    have e := (spread_equi hs hX).atList g (a::l)
    rw [List.map_cons] at e
    rw [e,t.same (s (p g*a)) (g*s a) (by rw [hs,map_mul,hs]),op_mul,post_comp]

lemma choose_on {s : D → G} (hs : ∀ a, p (s a) = a) (hF : Diagonal p ρ F)
    (a : D) (l : List D) : chooseOn s ρ F (a::l) = F (a::l) := by
  have e := hF.val (s a)⁻¹ (a::l)
  rw [map_inv,hs] at e
  rw [chooseOn,spread,e,post_comp,← op_mul,mul_inv_cancel,op,map_one]
  rfl
lemma spread_exact (hp : Function.Surjective p) (t : Triv p ρ)
    (hF : Diagonal p ρ F) (hz : F [] = 0)
    (hX : ∀ x, ∃ f, KFixed p f ∧ d f = F x) :
    ∃ H, Diagonal p ρ H ∧ H [] = 0 ∧ v H = F := by
  choose s hs using hp
  choose X hx hd using hX
  refine ⟨chooseOn s ρ X,choose_equi hs t hx,rfl,?_⟩
  funext l; rw [v_app]
  cases l with
  | nil => rw [chooseOn,map_zero,hz]
  | cons a l =>
    rw [chooseOn,spread,← post_d,← res_d,hd]
    exact choose_on hs hF _ _

end ProfiniteFibres.Ordinary.Twisted
