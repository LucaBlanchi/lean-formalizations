module

public import Proofs.Single.Realize

public import Proofs.Bridge

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power Covers
variable {J R H K : Type} [Group H] [Field K]
variable {D P Q B A Y : Type} [Group D] [Group P] [Group Q] [Group B]
variable {p : ℕ} (e : FreeGroup Bool →* P) (π : P →* Q) (q : D × P →* H) (b : D →* B)
    (v : H →* B × Q)

def second := q.comp (MonoidHom.inr D P)

def deep : Prop := ∀ g ∈ q.ker, π g.2 = 1

def projects : Prop :=
  (∀ a, v (q a) = (b a.1, π a.2)) ∧ v.ker = π.ker.map (second q)

theorem divide (hq : Function.Surjective q) (hb : Function.Surjective b)
    (hπ : Function.Surjective π) (hd : deep π q)
    (h : ∀ d, b d = 1 ↔ q (d,1) ∈ (second q).range) :
    ∃ v : H →* B × Q, Function.Surjective v ∧ projects π q b v := by
  have hh : q.ker ≤ (b.prodMap π).ker := by
    rintro ⟨d,a⟩ hg
    apply Prod.ext
    · apply (h d).mpr
      refine ⟨a⁻¹,?_⟩
      change q (1,a⁻¹) = q (d,1)
      rw [← one_mul (q (1,a⁻¹)),← MonoidHom.mem_ker.mp hg,← map_mul]
      simp
    exact hd _ hg
  obtain ⟨v,hv,he⟩ := quotient_map q _ hq (hb.prodMap hπ) hh
  refine ⟨v,hv,he,le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨⟨d,a⟩,rfl⟩ := hq x
    have hu := MonoidHom.mem_ker.mp hx
    rw [he] at hu
    have h₁ : b d = 1 := congrArg Prod.fst hu
    have h₂ : π a = 1 := congrArg Prod.snd hu
    obtain ⟨c,hc⟩ := (h d).mp h₁
    have hc' : (d,c⁻¹) ∈ q.ker := by
      rw [MonoidHom.mem_ker,show (d,c⁻¹) = (d,(1:P)) * (1,c)⁻¹ by simp,map_mul,map_inv,
        ← hc]; exact mul_inv_cancel _
    have ht : π c⁻¹ = 1 := hd _ hc'
    rw [map_inv,inv_eq_one] at ht
    refine ⟨c*a,by change π (c*a) = 1; rw [map_mul,ht,h₂,mul_one],?_⟩
    rw [map_mul,hc]
    change q (d,1)*q (1,a) = _
    rw [← map_mul]; simp
  rintro _ ⟨a,ha,rfl⟩
  change v (q (1,a)) = 1
  rw [he]
  exact Prod.ext (map_one b) ha

theorem reach [Finite H] (hg : IsPGroup p H)
    (hd : deep π q) (he : ∀ x : P, ∃ a, q (1,e a) = q (1,x))
    {χ : FreeGroup (Frame J R) →* P} (hu : covered p e π χ)
    (N : Subgroup H) (hn : ∀ j, q (1,χ (of (handle j true))) ∈ N) :
    π.ker.map (second q) ≤ N := by
  let t := second q
  have hh : Function.Surjective (t.rangeRestrict.comp e) := by
    intro x; obtain ⟨x,rfl⟩ := t.rangeRestrict_surjective x
    obtain ⟨a,ha⟩ := he x
    exact ⟨a,Subtype.ext ha⟩
  have hl : t.rangeRestrict.ker ≤ π.ker := by
    intro x hx
    exact hd (1,x) (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
  have hs := hu t.range (hg.to_subgroup _) t.rangeRestrict hh hl (N.comap t.range.subtype) hn
  rintro _ ⟨x,hx,rfl⟩
  exact hs ⟨x,hx,rfl⟩

end PadicBetti.Single
