module

public import Proofs.Trimming

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {D G M : Type} [AddCommGroup M] {F : Mix D G M}

def first (p : G → D) (F : Mix D G M) (x : List D) : Raw G M
  | [] => 0
  | a::y => F (p a::x) (a::y)

def ev (y : List G) : Raw G M →+ M :=
  ⟨⟨fun f => f y,rfl⟩,fun _ _ => rfl⟩

lemma d_eval (F : Mix D G M) (x : List D) (y : List G) :
    d F x y = d (post (ev y) F) x := congrFun (post_d (ev (M:=M) y) F) x

lemma d_first (p : G → D) (ht : d F = 0) (hz : ∀ x, F x [] = 0) : d (first p F) = F := by
  funext x y; rw [d_eval]
  cases y with
  | nil =>
    have e : post (ev []) (first p F) = 0 := rfl
    rw [e,map_zero,Pi.zero_apply,hz]
  | cons a y =>
    have e := d_eval F (p a::x) (a::y)
    rw [ht,Pi.zero_apply,Pi.zero_apply,d_cons,eq_comm,sub_eq_zero] at e
    exact e.symm
lemma first_trim (p : G → D) (n k : ℕ) (h : k ≠ n) (F : Mix D G M) :
    trim k (first p (trim n F)) = 0 := by
  funext x y; cases y with
  | nil => simp [trim_apply,crop,first]
  | cons a y =>
    simp only [trim_apply,crop,first,Pi.zero_apply]
    split_ifs <;> first | rfl | omega

variable [Group D] [Group G] {p : G →* D}
lemma Equi.first (h : Equi p F) : Equi p (first p F) := by
  intro a; funext x y
  cases y with
  | nil => rfl
  | cons g y =>
    rw [diag_app,res_apply,List.map_cons,Ordinary.first,map_mul,Ordinary.first]
    exact congrFun (h.atList a (p g::x)) (g::y)

lemma alone (h : Equi p F) (ht : T F = 0) (hz : ∀ x, F x [] = 0)
    (n : ℕ) : ∃ X, Equi p X ∧ (∀ x, X x [] = 0) ∧ trim n (F - T X) = 0 := by
  induction n with
  | zero =>
    refine ⟨0,Equi.zero,fun _ => rfl,?_⟩
    rw [map_zero,sub_zero]
    funext x y; cases y <;> simp [trim_apply,crop,hz]
  | succ n ih =>
    obtain ⟨X,hX,hx,hv⟩ := ih
    let B := F - T X
    have hc : T B = 0 := by unfold B; rw [map_sub,ht,TT,sub_zero]
    have he := VBound.edge n hc
    change trim n B = 0 at hv
    rw [hv,map_zero,neg_zero,map_zero] at he
    let Y := first p (trim (n+1) B)
    refine ⟨X + Y,hX.add (((h.sub hX.tot).trimmed _).first),fun x => ?_,?_⟩
    · change X x [] + 0 = 0; rw [hx,zero_add]
    have hy : d Y = trim (n+1) B := d_first _ he (by intro x; simp [trim_apply,crop])
    rw [map_add,← sub_sub]
    change trim (n+1) (B - T Y) = 0
    rw [map_sub,T_def,map_add,hy,trim_sign,trim_v,show trim n Y = 0 from
      first_trim _ _ _ (by omega) _,map_zero,map_zero,add_zero]
    have hh : trim (n+1) (trim (n+1) B) = trim (n+1) B := by
      funext x y; simp only [trim_apply,crop]; split <;> simp
    rw [hh,sub_self]

end ProfiniteFibres.Ordinary
