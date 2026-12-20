module

public import Novikov.TraceJetEstimate
public import Novikov.ChartFaceMotion
public import Novikov.Curvature.AbsoluteBounds

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

variable {G : Type*} [Group G]

theorem absolutePrefix_supported (n r m : ℕ) (hr : r ≤ m) (f : LocalForm)
    (hf : ∀ v, supportedOn (chartAxes (n+r)) (f v)) (v : ℤ → ℝ) :
    supportedOn (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r f) v) := by
  rw [absoluteTimeForm,shearSequence_eval]
  let z := concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)
  change supportedOn (chartAxes (n+m)) (inverseCumulativeHom n m (concatMotionForms n r (f z)))
  refine supportedOn_hom (S := chartAxes (n+r)) _ ?_ ?_ _ (concatMotionForms_supported n r _ (hf z))
  · intro b
    rw [inverseCumulativeHom_scalar]
    exact supportedOn.scalar _ _
  intro j hj
  have he := Finset.mem_Ico.mp hj
  have hj' : j ∈ chartAxes (n+m) := Finset.mem_Ico.mpr ⟨he.1,by omega⟩
  rw [inverseCumulativeHom_dv]
  split_ifs with h
  · rw [sub_eq_add_neg]
    exact supportedOn.add (supportedOn.dv hj') (supportedOn.neg (supportedOn.dv
      (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)))
  · exact supportedOn.dv hj'

theorem regular_traceFactor_supported (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) (x : ℕ×LocalForm)
    (hx : x∈traceGradedFactors (R.connection τ) p l) (v : ℤ → ℝ) :
    supportedOn (chartAxes (p.n+intervalNumber l)) (absoluteTimeForm p.n (intervalNumber l) x.2 v) := by
  obtain ⟨a,ha,rfl⟩ := gradedFactor_origin (R.connection τ) p l x hx
  obtain ⟨hr,labels,ha⟩ := ha
  let r := a.motions
  let n := p.n
  let m := intervalNumber l
  change supportedOn (chartAxes (n+m)) (absoluteTimeForm n m (concatMotionPullback n r a.coefficient) v)
  apply absolutePrefix_supported n r m hr
  intro w
  rcases ha with hcurv|⟨_,kind,hweighted⟩
  · have hf : supportedOn (chartAxes (n+r)) (Gr.d ((R.connection τ).form (n+r) labels) w) :=
      fun I hi=>chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) _ _ _ I hi
    rcases hcurv with h|h <;> rw [h]
    · exact hf
    · exact supportedOn.neg hf
  · have hf := (regular_weightedBody_support_depends R τ (n+r) labels kind).1 w
    rcases hweighted with h|h <;> rw [h]
    · exact hf
    · exact supportedOn.neg hf

theorem regular_traceProduct_supported (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : TraceChart G) (l : List (SingleLetter G)) (v : ℤ → ℝ) :
    supportedOn (chartAxes (p.n+intervalNumber l)) (absoluteTraceForm (R.connection τ) p l v) := by
  rw [absoluteTraceForm,← traceGradedFactors_forms,absoluteTimeForm_listProd]
  apply Novikov.supportedOn_list_prod
  intro a ha
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  exact regular_traceFactor_supported R τ p l x hx v

theorem traceJetBound_of_axes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : SmoothedWord G) (i : RowIndex G) (s : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (h : let p : TraceChart G := ⟨i.full.1,i.full.2.labels⟩
         ∀ r : List ℤ, r.length ≤ s → (∀ j∈r,j∈chartAxes p.n) → ∀ K : Finset ℤ,
           K ⊆ chartAxes (p.n+intervalNumber w.letters) → K.card = traceFactorWeight w.letters →
           |localDerivs r (absoluteTraceForm (R.connection τ) p w.letters) (traceAtInput p w.letters i.full.2.cuts) K| ≤ A) :
    TraceJetBound (R.connection τ) w i s A := by
  unfold TraceJetBound
  intro p r hr hrp K
  by_cases hK : K ⊆ chartAxes (p.n+intervalNumber w.letters)
  · by_cases hd : K.card = traceFactorWeight w.letters
    · exact h r hr hrp K hK hd
    have hz := localDerivs_degree (traceGradedFactors_absolute_degree (R.connection τ) p w.letters)
      r (traceAtInput p w.letters i.full.2.cuts) K (by exact_mod_cast hd)
    rw [absoluteTraceForm,hz,abs_zero]
    exact hA
  rw [localDerivs_coeff,show (fun v => absoluteTraceForm (R.connection τ) p w.letters v K) =
    (fun _ => 0) from funext fun v => regular_traceProduct_supported R τ p w.letters v K hK,
    formCoordinateDerivs_zero,abs_zero]
  exact hA

end Novikov.PathCalculus
