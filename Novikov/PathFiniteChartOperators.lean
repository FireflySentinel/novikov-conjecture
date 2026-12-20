module

public import Novikov.PathCovariantBounds
public import Novikov.ChartWordFaces

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators NNReal

theorem supportedOn_remove_omit {S : Finset ℤ} {j : ℤ} {f : Gr ℝ} (hf : supportedOn (insert j S) f) :
    supportedOn S (Gr.omitAxis j f) := by
  intro I hI
  rw [Gr.omitAxis_apply]
  by_cases hj : j∈I
  · simp [hj]
  · rw [ite_eq_right hj,hf]
    intro h; apply hI; intro i hi
    rcases Finset.mem_insert.mp (h hi) with rfl|hi'; exact (hj hi).elim; exact hi'

theorem supportedOn_remove_ins {S : Finset ℤ} {j : ℤ} {f : Gr ℝ} (hf : supportedOn (insert j S) f) :
    supportedOn S (Gr.ins j f) := by
  intro I hI
  rw [Gr.ins_apply]
  by_cases hj : j∈I
  · simp [hj]
  · rw [ite_eq_right hj,hf,smul_zero]
    intro h; apply hI; intro i hi
    rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hi)) with rfl|hi'; exact (hj hi).elim; exact hi'

theorem motionPullback_supportedOn (S : Finset ℤ) (j : ℤ) (f : LocalForm)
    (hf : ∀ v,supportedOn (insert j S) (f v)) (v : ℤ→ℝ) :
    supportedOn (insert j S) (motionPullback S j f v) := by
  unfold motionPullback motionHorizontal motionVertical horizontal
  refine supportedOn.add ?_ ?_
  · exact supportedOn_omit (hf _) _
  · exact supportedOn.mul (supportedOn.dv (Finset.mem_insert_self _ _))
      (supportedOn_omit (supportedOn.neg (supportedOn_interior (hf _) _)) _)

theorem motionPullback_dependsOnAxes (S : Finset ℤ) (j : ℤ) (f : LocalForm)
    (hf : DependsOnAxes (insert j S) f) : DependsOnAxes (insert j S) (motionPullback S j f) := by
  intro v w hv
  have he : f (moveCuts S j v)=f (moveCuts S j w) := by
    apply hf
    intro i hi
    unfold moveCuts
    have h := hv j (Finset.mem_insert_self _ _)
    split_ifs <;> simp [h,hv i hi]
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply,he]

variable {G : Type*} [Group G]

theorem weightedStep_finite (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (n : ℕ) (labels : Fin (n+1)→G)
    (f : LocalForm) (hf : ∀ v,supportedOn (chartAxes (n+1)) (f v)) (hd : DependsOnAxes (chartAxes (n+1)) f)
    (k : IntervalKind) (u : ℝ≥0) :
    let step := weightedStep (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)) k u
    (∀ v,supportedOn (chartAxes n) (step.apply f v)) ∧ DependsOnAxes (chartAxes n) (step.apply f) := by
  let c := (R.connection τ).coeff (n+1) (Fin.snoc labels 1)
  let S := chartAxes n
  let j : ℤ := n
  let a := (weightedBody S j c k).coefficient
  let h := a*motionPullback S j f
  have ha := regular_weightedBody_support_depends R τ n labels k
  have hm : ∀ v,supportedOn (insert j S) (motionPullback S j f v) := motionPullback_supportedOn S j f (by simpa [S,j,← chartAxes_succ] using hf)
  have hdep : DependsOnAxes (insert j S) (motionPullback S j f) := motionPullback_dependsOnAxes S j f (by simpa [S,j,← chartAxes_succ] using hd)
  have haxes (v : ℤ→ℝ) : supportedOn (insert j S) (h v) := supportedOn.mul
    (fun I hI=>ha.1 v I (fun hsub=>hI (hsub.trans (Finset.subset_insert _ _)))) (hm v)
  have hd' : DependsOnAxes (insert j S) h := by
    intro v w he
    change a v*motionPullback S j f v=a w*motionPullback S j f w
    have ha' : a v=a w := ha.2 v w (by simpa [S,j,chartAxes_succ] using he)
    rw [hdep v w he,ha']
  have hupdate (v w : ℤ→ℝ) (he : ∀ i∈S,v i=w i) : h (update v j (u:ℝ))=h (update w j (u:ℝ)) := by
    apply hd'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp
    · by_cases h : i=j
      · subst i; simp
      · rw [update_of_ne h,update_of_ne h,he i hi]
  constructor
  · intro v
    cases k
    · exact supportedOn_remove_ins (haxes (update v j u))
    · exact supportedOn_remove_ins (haxes (update v j u))
    · exact supportedOn_remove_omit (haxes (update v j u))
    · exact supportedOn_remove_omit (haxes (update v j u))
  · intro v w he
    cases k
    · exact congrArg (Gr.ins j) (hupdate v w he)
    · exact congrArg (Gr.ins j) (hupdate v w he)
    · exact congrArg (Gr.omitAxis j) (hupdate v w he)
    · exact congrArg (Gr.omitAxis j) (hupdate v w he)

def FiniteChartFamily (f : ChartFamily G) : Prop := chartFiniteAxes f ∧ chartFiniteDependence f

theorem FiniteChartFamily.translation (f : ChartFamily G) (hf : FiniteChartFamily f) (g : G) :
    FiniteChartFamily (translationOperator g f) := ⟨fun n labels=>hf.1 n (fun i=>g⁻¹*labels i),fun n labels=>hf.2 n (fun i=>g⁻¹*labels i)⟩

omit [Group G] in
theorem FiniteChartFamily.parity (f : ChartFamily G) (hf : FiniteChartFamily f) :
    FiniteChartFamily (parityOperator f) := ⟨fun n labels v I hI=>by simp [parityOperator_def,Gr.bar_apply,hf.1 _ _ _ _ hI],
      fun n labels v w he=>congrArg Gr.bar (hf.2 n labels v w he)⟩

theorem FiniteChartFamily.curvature (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : ChartFamily G)
    (hf : FiniteChartFamily f) : FiniteChartFamily ((R.connection τ).O f) := by
  refine ⟨?_,?_⟩
  · intro n labels v
    exact supportedOn.mul (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) n labels v) (hf.1 _ _ _)
  · intro n labels v w he
    unfold ChartConnection.O
    have hcurv : Gr.d ((R.connection τ).form n labels) v=Gr.d ((R.connection τ).form n labels) w := chartFiniteDependence_d (R.finiteDependence τ) n labels v w he
    rw [hcurv,hf.2 n labels v w he]

theorem FiniteChartFamily.differential (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : ChartFamily G)
    (hf : FiniteChartFamily f) : FiniteChartFamily ((R.connection τ).D f) := by
  refine ⟨?_,?_⟩
  · intro n labels v
    exact supportedOn.add (chartFiniteAxes_d hf.1 hf.2 n labels v)
      (supportedOn.mul (R.finiteAxes τ n labels v) (hf.1 _ _ _))
  · intro n labels v w he
    unfold ChartConnection.D covariant
    have hd : Gr.d (f n labels) v=Gr.d (f n labels) w := chartFiniteDependence_d hf.2 n labels v w he
    have ha : (R.connection τ).form n labels v=(R.connection τ).form n labels w := R.finiteDependence τ n labels v w he
    rw [hd,ha,hf.2 n labels v w he]

theorem FiniteChartFamily.interval (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (f : ChartFamily G)
    (hf : FiniteChartFamily f) (k : IntervalKind) (u : ℝ≥0) :
    FiniteChartFamily (applySingle (R.connection τ) (.interval k u) f) := by
  have h (n : ℕ) (labels : Fin (n+1)→G) := weightedStep_finite R τ n labels (f (n+1) (Fin.snoc labels 1))
    (hf.1 _ _) (hf.2 _ _) k u
  have he (n : ℕ) (labels : Fin (n+1)→G) : applySingle (R.connection τ) (.interval k u) f n labels =
      (weightedStep (chartAxes n) (n:ℤ) ((R.connection τ).coeff (n+1) (Fin.snoc labels 1)) k u).apply (f (n+1) (Fin.snoc labels 1)) := by
    funext v
    rw [weightedStep_apply]
    cases k <;> rfl
  constructor
  · intro n labels v
    rw [he]
    exact (h n labels).1 v
  · intro n labels
    rw [he]
    exact (h n labels).2

theorem FiniteChartFamily.singleWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (l : List (SingleLetter G))
    (f : ChartFamily G) (hf : FiniteChartFamily f) : FiniteChartFamily (applySingleWord (R.connection τ) l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    change FiniteChartFamily (applySingle (R.connection τ) a (applySingleWord (R.connection τ) l f))
    cases a with
    | translate g => exact ih.translation _ g
    | curvature => exact ih.curvature R τ _
    | interval k u => exact ih.interval R τ _ k u

theorem FiniteChartFamily.differential_iterate (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (f : ChartFamily G) (hf : FiniteChartFamily f) (t : ℕ) : FiniteChartFamily ((R.connection τ).D^[t] f) := by
  induction t with
  | zero => exact hf
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.differential R τ _

end Novikov.PathCalculus
