module

public import Novikov.ChartFaceMaps
public import Novikov.TraceKernel
public import Novikov.PathTraceAbsolute

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function MeasureTheory
open scoped NNReal ContDiff

variable {G : Type*} [Group G] {n : ℕ}

theorem supportedOn_hom {S T : Finset ℤ} (φ : Gr ℝ →+* Gr ℝ)
    (hscalar : ∀ a, supportedOn T (φ (Gr.scalar a)))
    (hdv : ∀ i ∈ S, supportedOn T (φ (Gr.dv i)))
    (f : Gr ℝ) (hf : supportedOn S f) : supportedOn T (φ f) := by
  have hmon (I : Finset ℤ) (hI : I⊆S) : supportedOn T (φ (monomialForm I)) := by
    induction I using Finset.induction_on_min with
    | empty =>
      rw [monomialForm_empty,Gr.one_eq_scalar]
      exact hscalar 1
    | insert i I hmin ih =>
      rw [monomialForm_insert_min i I hmin,map_mul]
      exact (hdv i (hI (Finset.mem_insert_self _ _))).mul
        (ih (fun j hj => hI (Finset.mem_insert_of_mem hj)))
  rw [supportedOn_expansion S f hf,map_sum]
  apply supportedOn.sum
  intro I hI
  rw [map_mul]
  exact (hscalar _).mul (hmon I (Finset.mem_powerset.mp hI))

theorem motionFormHom_axes (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+1)) f) :
    supportedOn (chartAxes (n+1)) (motionFormHom (chartAxes n) n f) := by
  apply supportedOn_hom _ _ _ f hf
  · intro a; rw [motionFormHom_scalar]; exact supportedOn.scalar _ _
  · intro i hi
    rw [motionFormHom_dv]
    have hn : (n:ℤ) ∈ chartAxes (n+1) := by simp [chartAxes]
    split_ifs
    · exact (supportedOn.dv hn).neg
    · exact (supportedOn.dv hi).add (supportedOn.dv hn).neg
    · exact supportedOn.dv hi

theorem insAxis_chart_support (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+1)) f) :
    supportedOn (chartAxes n) (Gr.ins n f) := by
  intro I hI
  rw [Gr.ins_apply]
  split_ifs with hn
  · rfl
  · have hnot : ¬ insert (n:ℤ) I ⊆ chartAxes (n+1) := by
      intro he
      rw [chartAxes_succ_insert] at he
      apply hI
      intro i hi
      rcases Finset.mem_insert.mp (he (Finset.mem_insert_of_mem hi)) with h|h
      · exact False.elim (hn (h ▸ hi))
      · exact h
    rw [hf _ hnot,smul_zero]

theorem appendCuts_valid (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    validCutCoordinates (appendCuts v u) := by
  let c : Chart Unit n := ⟨fun _ => (), v, hv.1,hv.2⟩
  exact ⟨(c.append () u).ordered,(c.append () u).nonpos⟩

def relativeCoordinates (v : Fin n→ℝ) (u : ℝ≥0) : ℤ→ℝ :=
  Function.update (cutCoordinates v) (n:ℤ) (u:ℝ)

theorem relative_moveCuts (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    moveCuts (chartAxes n) (n:ℤ) (relativeCoordinates v u) = cutCoordinates (appendCuts v u) := by
  let c : Chart Unit n := ⟨fun _ => (), v,hv.1,hv.2⟩
  exact FullChart.coordinates_append c () u

omit [Group G] in
theorem motionValue_axes {f : ChartFamily G} (hf : ValidAxisSupport f) (labels : Fin (n+2)→G)
    (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    supportedOn (chartAxes (n+1))
      (motionPullback (chartAxes n) n (f (n+1) labels) (relativeCoordinates v u)) := by
  rw [motionPullback_eval,relative_moveCuts v hv u]
  exact motionFormHom_axes n _ (hf (n+1) labels (appendCuts v u) (appendCuts_valid v hv u))

omit [Group G] in
theorem motionVertical_axes {f : ChartFamily G} (hf : ValidAxisSupport f) (labels : Fin (n+2)→G)
    (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    supportedOn (chartAxes n)
      (motionVertical (chartAxes n) n (f (n+1) labels) (relativeCoordinates v u)) := by
  rw [← vertical_motionPullback]
  exact insAxis_chart_support n _ (motionValue_axes hf labels v hv u)

omit [Group G] in
theorem ChartFace.motionValue (s : ChartFace n) {f : ChartFamily G} (hf : FaceCompatible f)
    (hAxes : ValidAxisSupport f) (labels : Fin (n+1)→G) (g h : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    s.hom (motionPullback (chartAxes (n+1)) (n+1:ℕ) (f (n+2) (Fin.snoc (s.labels labels g) h))
      (relativeCoordinates (s.cuts v) u)) =
      motionPullback (chartAxes n) n (f (n+1) (Fin.snoc labels h)) (relativeCoordinates v u) := by
  rw [motionPullback_eval,motionPullback_eval,relative_moveCuts _ (s.valid v hv),relative_moveCuts _ hv]
  have hsupport := hAxes (n+2) (Fin.snoc (s.labels labels g) h) (Novikov.PathCalculus.appendCuts (s.cuts v) u)
    (appendCuts_valid _ (s.valid v hv) u)
  rw [s.motionHom _ _ hsupport,s.appendLabels,s.appendCuts]
  exact congrArg (motionFormHom (chartAxes n) n)
    (hf (n+1) (.duplicate s.extend) (Fin.snoc labels h) g (Novikov.PathCalculus.appendCuts v u) (appendCuts_valid v hv u))

omit [Group G] in
theorem ChartFace.motionVerticalValue (s : ChartFace n) {f : ChartFamily G} (hf : FaceCompatible f)
    (hAxes : ValidAxisSupport f) (labels : Fin (n+1)→G) (g h : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    s.hom (motionVertical (chartAxes (n+1)) (n+1:ℕ) (f (n+2) (Fin.snoc (s.labels labels g) h))
      (relativeCoordinates (s.cuts v) u)) =
      motionVertical (chartAxes n) n (f (n+1) (Fin.snoc labels h)) (relativeCoordinates v u) := by
  rw [← vertical_motionPullback,← vertical_motionPullback]
  change s.hom (Gr.ins _ _) = Gr.ins _ _
  rw [s.ins_append _ _ (motionValue_axes hAxes (Fin.snoc (s.labels labels g) h) _ (s.valid v hv) u),
    s.motionValue hf hAxes labels g h v hv u]

omit [Group G] in
theorem ChartFace.motionHorizontalValue (s : ChartFace n) {f : ChartFamily G} (hf : FaceCompatible f)
    (hAxes : ValidAxisSupport f) (labels : Fin (n+1)→G) (g h : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    s.hom (motionHorizontal (chartAxes (n+1)) (n+1:ℕ) (f (n+2) (Fin.snoc (s.labels labels g) h))
      (relativeCoordinates (s.cuts v) u)) =
      motionHorizontal (chartAxes n) n (f (n+1) (Fin.snoc labels h)) (relativeCoordinates v u) := by
  rw [← horizontal_motionPullback,← horizontal_motionPullback]
  change s.hom (Gr.omitAxis _ _) = Gr.omitAxis _ _
  rw [s.omit_append,s.motionValue hf hAxes labels g h v hv u]

theorem ChartFace.appendedCoeff (s : ChartFace n) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    s.hom f {(n:ℤ)} = f {((n+1:ℕ):ℤ)} := by
  have h := congrArg (fun F : Gr ℝ => F ∅) (s.ins_append S f hf)
  simpa [s.empty,Gr.ins_apply,Finset.filter_singleton] using h.symm

theorem ChartFace.transportWeightValue (s : ChartFace n) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    transportWeight (n+1:ℕ) (pulledConnectionCoeff (chartAxes (n+1)) (n+1:ℕ)
      ((R.connection τ).coeff (n+2) (Fin.snoc (s.labels labels g) 1))) (relativeCoordinates (s.cuts v) u) =
    transportWeight n (pulledConnectionCoeff (chartAxes n) n
      ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))) (relativeCoordinates v u) := by
  unfold transportWeight logarithmicTransport timeIntegral
  simp only [relativeCoordinates,update_self,Function.update_idem]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht0 : 0 ≤ t := by
    rcases Set.mem_uIcc.mp ht with h|h
    · exact h.1
    · exact u.property.trans h.1
  let z : ℝ≥0 := ⟨t,ht0⟩
  have h := s.motionValue (R.faceCompatible_form τ) (ValidAxisSupport.of_finiteAxes (R.finiteAxes τ)) labels g 1 v hv z
  have haxes := motionValue_axes (ValidAxisSupport.of_finiteAxes (R.finiteAxes τ)) (Fin.snoc (s.labels labels g) 1)
    (s.cuts v) (s.valid v hv) z
  have hh := (s.appendedCoeff _ _ haxes).symm.trans (congrArg (fun F : Gr ℝ => F {(n:ℤ)}) h)
  unfold ChartConnection.form at hh
  simp only [motion_pullback_oneForm,Gr.oneForm_singleton,relativeCoordinates] at hh
  exact hh

end Novikov.PathCalculus
