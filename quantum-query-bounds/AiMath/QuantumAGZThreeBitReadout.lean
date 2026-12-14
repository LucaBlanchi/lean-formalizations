module

public import AiMath.QuantumAGZThreeBit
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.SymmetricExactQuery

@[expose] public section

namespace AiMath.QuantumAGZThreeBit
open AiMath.Quantum Cslib Cslib.BitString PaperLib.QueryComplexity

theorem readout_xor_coords {n : ℕ} (i j : Fin n) :
    ReadoutComputableInMod 2 (fun x : Cube n => xor (x i) (x j)) 1 := by
  have h := readoutComputableInMod_xor_of_two_dvd (n:=n) (d:=2) (dvd_refl 2) i j
  convert h using 1

theorem readout_affine_coords {n : ℕ} [NeZero n] (c u v : Bool) (i j : Fin n) :
    ReadoutComputableInMod 2
      (fun x : Cube n => xor c (xor (u && x i) (v && x j))) 1 := by
  have hb : ReadoutComputableInMod 2
      (fun x : Cube n => xor (u && x i) (v && x j)) 1 := by
    cases u <;> cases v
    · simpa using (readoutComputableInMod_const (n:=n) (d:=2) false).pad (by omega : 0≤1)
    · simpa using readoutComputableInMod_coord (n:=n) (d:=2) (by omega) j
    · simpa using readoutComputableInMod_coord (n:=n) (d:=2) (by omega) i
    · simpa using readout_xor_coords i j
  simpa [Function.comp_def] using hb.map (fun b => xor c b)

theorem parityInput_reconstruct : ∀p : Fin 3, ∀x : Cube 3,
    parityInput p (xor (x (pairLeft p)) (x (pairRight p)))
      (x (pairLeft p)) (x (pairOther p)) = x := by decide

theorem readout_parityFirst (t : Fin 256) (h : ParityFirst t) :
    ReadoutComputableInMod 2 (table t) 2 := by
  obtain ⟨p,hp⟩ := h
  have hfirst := readout_xor_coords (pairLeft p) (pairRight p)
  change ReadoutComputableInMod 2 (table t) (1+1)
  refine hfirst.bind_fun fun z => ?_
  obtain ⟨c,u,v,ha⟩ := hp z
  exact (readout_affine_coords c u v (pairLeft p) (pairOther p)).weaken
    fun x b hb hz => by
      have hr : parityInput p z (x (pairLeft p)) (x (pairOther p)) = x := by
        rw [hz]
        exact parityInput_reconstruct p x
      have hh := ha (x (pairLeft p)) (x (pairOther p))
      rw [hr] at hh
      exact hb.trans hh.symm

theorem readout_npn {r : Fin 256} {T : ℕ}
    (h : ReadoutComputableInMod 2 (table r) T)
    (p : Fin 6) (flip : Fin 8) (output : Bool) :
    ReadoutComputableInMod 2 (npnValue r p flip output) T := by
  let e : Fin 3 ↪ Fin 3 := ⟨permutation p, (permutation_bijective p).injective⟩
  have hm := (h.compXorMask (decode flip)).subinstance e
  change ReadoutComputableInMod 2
    (fun x => xor (table r (fun i => xor (x (permutation p i)) (decode flip i))) output) T
  simpa [Function.comp_def, e] using hm.map (fun b => xor b output)

theorem readout_orbit {r t : Fin 256} {T : ℕ}
    (h : ReadoutComputableInMod 2 (table r) T) (ht : InOrbit r t) :
    ReadoutComputableInMod 2 (table t) T := by
  obtain ⟨p,flip,output,hh⟩ := ht
  have he : npnValue r p flip output = table t := funext hh
  simpa only [he] using readout_npn h p flip output

theorem readout_exact_orbit_representative : ReadoutComputableInMod 2 (table 22) 2 := by
  have he : table 22 = exactFun 3 1 := by
    funext x
    simp only [exactFun, Cslib.BitString.weight_eq_sum_toNat]
    revert x
    decide
  rw [he]
  exact readoutComputableInMod_exact (by omega : 1≤3)

/-- This reduces the three-bit base to two concrete exact algorithms, rather
than assuming a classification of quantum query complexity. -/
theorem table_readout_of_two_residuals
    (h7 : ReadoutComputableInMod 2 (table 7) 2)
    (h25 : ReadoutComputableInMod 2 (table 25) 2)
    (t : Fin 256) (ht : ¬IsNeedle (table t)) :
    ReadoutComputableInMod 2 (table t) 2 := by
  rcases table_classification t with hn | hp | he | hseven | htwentyfive
  · exact (ht ((needle_iff_isNeedle t).mp hn)).elim
  · exact readout_parityFirst t hp
  · exact readout_orbit readout_exact_orbit_representative he
  · exact readout_orbit h7 hseven
  · exact readout_orbit h25 htwentyfive

#print axioms table_readout_of_two_residuals
end AiMath.QuantumAGZThreeBit
