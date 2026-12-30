module

public import Proofs.Diagonal
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

def KFixed (p : G →* D) (f : Raw G M) := ∀ a : p.ker, res (a.val * ·) f = f
variable {f g : Raw G M}

lemma KFixed.sub (hf : KFixed p f) (hg : KFixed p g) : KFixed p (f-g) := by
  intro a; rw [map_sub,hf a,hg a]
lemma KFixed.smul (hf : KFixed p f) (m : ℕ) : KFixed p (m • f) := by
  intro a; rw [map_nsmul,hf a]
lemma KFixed.back (hf : KFixed p f) : Invariant (res p.ker.subtype f) := by
  intro a
  change res (a * ·) (res p.ker.subtype f) = _
  rw [res_res,show p.ker.subtype ∘ (a * ·) = (a.val * ·) ∘ p.ker.subtype from rfl,← res_res,hf a]

lemma KFixed.shift (hf : KFixed p f) (a b : G) (h : p a = p b) :
    res (a * ·) f = res (b * ·) f := by
  let c : p.ker := ⟨a*b⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]⟩
  rw [show (a * ·) = (c.val * ·) ∘ (b * ·) from funext (fun x => by
    change a*x = a*b⁻¹*(b*x)
    group),← res_res,hf c]

def spread (s : D → G) (X : Mix D G M) : Mix D G M
  | [] => 0
  | a::l => res ((s a)⁻¹ * ·) (X ((a::l).map (a⁻¹ * ·)))

lemma spread_equi {s : D → G} (hs : ∀ a, p (s a) = a)
    (hX : ∀ x, KFixed p (F x)) : Equi p (spread s F) := by
  intro g; funext l; rw [diag_app]
  cases l with
  | nil => exact map_zero _
  | cons a l =>
    rw [List.map_cons,spread,spread,res_res]
    have h : (p g*a :: l.map (p g * ·)).map ((p g*a)⁻¹ * ·) =
        (a::l).map (a⁻¹ * ·) := by
      simp only [List.map_cons,inv_mul_cancel,List.map_map]
      rw [show ((p g*a)⁻¹ * ·) ∘ (p g * ·) = (a⁻¹ * ·) from funext fun x => by
        simp [mul_assoc]]
    rw [h,show ((s (p g*a))⁻¹ * ·) ∘ (g * ·) = ((s (p g*a))⁻¹*g * ·) from
      funext fun _ => (mul_assoc _ _ _).symm]
    apply (hX _).shift
    simp [hs,mul_assoc]

lemma spread_on {s : D → G} (hs : ∀ a, p (s a) = a) (hF : Equi p F)
    (a : D) (l : List D) : spread s F (a::l) = F (a::l) := by
  unfold spread
  simpa only [map_inv,hs] using hF.atList (s a)⁻¹ (a::l)
lemma spread_exact (hp : Function.Surjective p) (hF : Equi p F) (hz : F [] = 0)
    (hX : ∀ x, ∃ f, KFixed p f ∧ d f = F x) :
    ∃ H, Equi p H ∧ H [] = 0 ∧ v H = F := by
  choose s hs using hp
  choose X hx hd using hX
  refine ⟨spread s X,spread_equi hs hx,rfl,?_⟩
  funext l; rw [v_app]
  cases l with
  | nil => rw [spread,map_zero,hz]
  | cons a l => rw [spread,← res_d,hd]; exact spread_on hs hF _ _

end ProfiniteFibres.Ordinary
