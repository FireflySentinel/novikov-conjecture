module

public import NovikovDefinitions.Curvature
public import NovikovDefinitions.OperatorWords

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Function
open scoped BigOperators ContDiff NNReal Classical

namespace Novikov.PathCalculus

def covariant (a f : LocalForm) : LocalForm := fun v => Gr.d f v + a v * f v

def motionPullback (S : Finset ℤ) (j : ℤ) (f : LocalForm) : LocalForm :=
  fun v => motionHorizontal S j f v + Gr.dv j * motionVertical S j f v

def timeIntegral (j : ℤ) (f : (ℤ → ℝ) → ℝ) (v : ℤ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..v j, f (update v j t)

def pulledConnectionCoeff (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = j then -(∑ k ∈ insert j S, c (moveCuts S j v) k) else c (moveCuts S j v) i

def initialConnection (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) : LocalForm :=
  fun v => Gr.oneForm (fun i => if i=j then 0 else c (update v j 0) i)

def logarithmicTransport (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) : (ℤ → ℝ) → ℝ :=
  timeIntegral j (fun v => c v j)

def transportWeight (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) : (ℤ → ℝ) → ℝ :=
  fun v => Real.exp (logarithmicTransport j c v)

def curvatureIntegral (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) : LocalForm := fun v =>
  Gr.oneForm (fun i => if i=j then 0 else timeIntegral j
    (fun w => Gr.pd j (fun z => c z i) w - Gr.pd i (fun z => c z j) w) v)

def integrateForm (j : ℤ) (f : LocalForm) : LocalForm := fun v => ⟨fun I => timeIntegral j (fun w => f w I) v⟩

def weightedPullback (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (f : LocalForm) : LocalForm :=
  fun v => transportWeight j (pulledConnectionCoeff S j c) v • motionPullback S j f v

def weightedK (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (f : LocalForm) : LocalForm :=
  horizontal j (weightedPullback S j c f)

def weightedH (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (f : LocalForm) : LocalForm :=
  vertical j (weightedPullback S j c f)

def weightedY (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (f : LocalForm) : LocalForm :=
  fun v => -(curvatureIntegral j (pulledConnectionCoeff S j c) v * weightedH S j c f v)

def weightedL (S : Finset ℤ) (j : ℤ) (c : (ℤ → ℝ) → ℤ → ℝ) (f : LocalForm) : LocalForm :=
  fun v => curvatureIntegral j (pulledConnectionCoeff S j c) v * weightedK S j c f v

namespace ChartConnection

variable {G : Type*} [Group G] (C : ChartConnection G)

def D (f : ChartFamily G) : ChartFamily G := fun n labels => covariant (C.form n labels) (f n labels)

def O (f : ChartFamily G) : ChartFamily G := fun n labels v => Gr.d (C.form n labels) v * f n labels v

def K (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (weightedK (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1)))

def H (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (weightedH (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1)))

def L (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (weightedL (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1)))

def Y (u : ℝ≥0) (f : ChartFamily G) : ChartFamily G := fun n labels =>
  evalAtTime (n : ℤ) u (weightedY (chartAxes n) (n : ℤ) (C.coeff (n+1) (Fin.snoc labels 1)) (f (n+1) (Fin.snoc labels 1)))

end ChartConnection


end Novikov.PathCalculus

