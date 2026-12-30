module

public import Proofs.Trimming

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D E M : Type} [Group G] [Group D] [Group E] [AddCommGroup M]
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

structure Refines (p : G →* D) (q : G →* E) (u : E →* D) : Prop where
  onto : Function.Surjective q
  agree : ∀ a, u (q a) = p a

variable (h : Refines p q u)

include h
lemma Refines.equi (hF : Equi p F) : Equi q (res u F) := by
  intro a; funext l
  rw [diag_app,res_apply,List.map_map,show u ∘ (q a * ·) = (p a * ·) ∘ u from
    funext fun x => by simp [h.agree],← List.map_map,hF.atList]; rfl

lemma Refines.column (hF : Column p n F) : Column q n (res u F) :=
  ⟨h.equi hF.1,hF.2.1,fun x => ⟨(hF.2.2 _).1,(h.equi hF.1).ker x,(hF.2.2 _).2.2⟩⟩
lemma Refines.le : q.ker ≤ p.ker := by
  intro g hg
  rw [MonoidHom.mem_ker,← h.agree,show q g = 1 from hg,map_one]
def Refines.ι : q.ker →* p.ker := Subgroup.inclusion h.le

omit h in
lemma Refines.identity (hp : Function.Surjective p) : Refines p p (MonoidHom.id D) :=
  ⟨hp,fun _ => rfl⟩

omit h [Group D] [Group E] [Group G] in
lemma total_res (u : E → D) (F : Mix D G M) : res u (T F) = T (res u F) := by
  rw [T_def,map_add,res_d,← sgn_res,T_def]; rfl

omit h [Group D] [Group E] [Group G] in
lemma bound_res (u : E → D) (hF : VBound n F) : VBound n (res u F) := by
  intro k hk; change res u (trim k F) = _
  rw [hF _ hk,map_zero]

end ProfiniteFibres.Ordinary
