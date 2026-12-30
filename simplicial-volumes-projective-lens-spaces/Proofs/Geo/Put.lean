module

public import Proofs.Geo.Pair

/-! Transporting detected bar cycles to singular cycles without increasing support. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def put (h : Order N r) (q : n+1 ≤ N) (w : Word (ZMod r)) :
    Sc A (Lens h) (n+1) :=
  if e : w.length = n then cell (realize h q w e) else 0

def place (h : Order N r) (q : n+1 ≤ N) (z : Chain (ZMod r)) :
    Sc F (Lens h) (n+1) := (z.map (put h q)).sum

lemma place_size (h : Order N r) (q : n+1 ≤ N) (z : Chain (ZMod r)) :
    (place h q z).support.card ≤ z.length := by
  unfold place
  induction z with
  | nil => simp
  | cons w z ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    refine (card_le_card Finsupp.support_add).trans ((card_union_le _ _).trans ?_)
    have e : (put (A:=F) h q w).support.card ≤ 1 := by
      unfold put
      split <;> simp [cell]
    omega

lemma place_eval (h : Order N r) (q : n+1 ≤ N) (f : Word (ZMod r) → F)
    {z : Chain (ZMod r)} (u : Uniform z n) :
    pair h n f (place h q z) = CyclicBar.eval z f := by
  rw [place,CyclicBar.eval,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp [put,u _ hw,read_realize]

lemma put_face (h : Order N r) (q : n+2 ≤ N) (g : Sc A (Lens h) (n+1) →ₗ[A] A)
    (w : Word (ZMod r)) (e : w.length = n+1) :
    g (bd (put h q w)) = signed (g ∘ put h (by omega : n+1 ≤ N)) w := by
  obtain ⟨v,rfl⟩ := edges_all w e
  rw [signed_eq,put,dite_eq_left (edges_len _),realize_edges,bd_cell,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,realize_face,Function.comp_apply,put,dite_eq_left (edges_len _)]

lemma place_cycle (h : Order N r) (q : n+2 ≤ N) {z : Chain (ZMod r)}
    (u : Uniform z (n+1)) (hz : CyclicBar.Cycle z) : bd (place h q z) = 0 := by
  ext x
  let g : Sc F (Lens h) (n+1) →ₗ[F] F := Finsupp.lapply x
  change g (bd _) = 0
  rw [place,map_list_sum,map_list_sum,List.map_map,List.map_map]
  refine Eq.trans ?_ (hz (g ∘ put h (by omega : n+1 ≤ N)))
  rw [CyclicBar.eval,←signed_two]
  exact congrArg List.sum (List.map_congr_left (fun w hw => put_face h q g w (u w hw)))

end CyclicBar.Geo
