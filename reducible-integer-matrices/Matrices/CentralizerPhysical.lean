module

public import Matrices.CentralizerBlockDensity
public import Matrices.PrescribedLayerGroup

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Module
open scoped ENNReal Classical
noncomputable section

variable {n m : ℕ}

def physicalReal (g : LayerGroup n) (h : LayerGroup m) (Y : Rect n m RatAdele) :=
  g.1.val * (Matrix.of fun i j => (Y i j).1) * h.1.inv

def physicalFinite (g : LayerGroup n) (h : LayerGroup m) (Y : Rect n m RatAdele) :=
  g.2.val * (Matrix.of fun i j => (Y i j).2) * h.2.inv

def physicalRegion (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) : Set (Rect n m RatAdele) :=
  {Y | (∀ i j, |physicalReal g h Y i j| ≤ T) ∧ (∀ i j, physicalFinite g h Y i j ∈ finInt ℚ)}

def physicalTest (g : LayerGroup n) (h : LayerGroup m) (T : ℝ) : Rect n m RatAdele → ℝ≥0∞ :=
  (physicalRegion g h T).indicator fun _ => 1

end
end Matrices.Prescribed
