module

public import Novikov.PathBodyBound
public import Novikov.PathProductDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped BigOperators ContDiff

theorem localDerivs_smooth (l : List ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.GCD ∞ (localDerivs l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact gcd_gpd i ih

theorem localDerivs_interior (l : List ℤ) (S : Finset ℤ) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    localDerivs l (fun v => Gr.interior S (f v)) = fun v => Gr.interior S (localDerivs l f v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [localDerivs,ih]
    funext v
    exact Gr.gpd_interior ((localDerivs_smooth l f hf).of_le (by simp)) S i v

theorem gpd_motionVertical_other (S : Finset ℤ) {i j : ℤ} (h : i ≠ j) (f : LocalForm) (hf : Gr.GCD ∞ f) :
    Gr.gpd i (motionVertical S j f) = motionVertical S j (Gr.gpd i f) := by
  funext v
  unfold motionVertical
  rw [gpd_horizontal]
  change Gr.omitAxis j (Gr.gpd i (-(fun w => Gr.interior (insert j S) (f (moveCuts S j w))) : LocalForm) v) = _
  rw [gpd_neg]
  have hcomp : Gr.GCD 1 (f ∘ moveCuts S j) := fun I => cd_moveCuts S j ((hf I).of_le (by simp))
  change Gr.omitAxis j (-Gr.gpd i (fun w => Gr.interior (insert j S) ((f ∘ moveCuts S j) w)) v) = _
  rw [Gr.gpd_interior hcomp]
  have he : Gr.gpd i (f ∘ moveCuts S j) v = Gr.gpd i f (moveCuts S j v) := by
    ext I
    exact pd_moveCuts_other S h ((hf I).of_le (by simp)) v
  rw [he]
  rfl

theorem localDerivs_motionVertical_other (S : Finset ℤ) (j : ℤ) (l : List ℤ) (hl : ∀ i∈l,i ≠ j)
    (f : LocalForm) (hf : Gr.GCD ∞ f) :
    localDerivs l (motionVertical S j f) = motionVertical S j (localDerivs l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [localDerivs,ih (fun i hi => hl i (by simp [hi]))]
    exact gpd_motionVertical_other S (hl i (by simp)) (localDerivs l f) (localDerivs_smooth l f hf)

theorem formCoordinateDerivs_dependsOn (S : Finset ℤ) (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : DependsOnAxes S f) :
    DependsOnAxes S (formCoordinateDerivs l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

theorem formCoordinateDerivs_zero_outside (S : Finset ℤ) (l : List ℤ) (f : (ℤ→ℝ)→ℝ) (hf : DependsOnAxes S f)
    (h : ∃ i∈l,i∉S) : formCoordinateDerivs l f = fun _ => 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases hi : i∈S
    · have hl : ∃ k∈l,k∉S := by
        obtain ⟨k,hk,hkn⟩ := h
        rcases List.mem_cons.mp hk with rfl|hk
        · exact (hkn hi).elim
        · exact ⟨k,hk,hkn⟩
      rw [formCoordinateDerivs,ih hl]
      funext v; exact Gr.pd_const i (0:ℝ) v
    · funext v
      exact (formCoordinateDerivs_dependsOn S l f hf).pd_zero hi v

variable {G : Type*} [Group G]

omit [Group G] in
theorem localDerivs_finiteAxes {f : ChartFamily G} (hf : chartFiniteAxes f) (n : ℕ)
    (labels : Fin (n+1)→G) (l : List ℤ) (v : ℤ→ℝ) :
    supportedOn (chartAxes n) (localDerivs l (f n labels) v) := by
  intro I hI
  rw [localDerivs_coeff,show (fun w => f n labels w I) = fun _ => 0 from funext fun w => hf n labels w I hI,formCoordinateDerivs_zero]

omit [Group G] in
theorem localDerivs_finiteDependence {f : ChartFamily G} (hf : chartFiniteDependence f) (n : ℕ)
    (labels : Fin (n+1)→G) (l : List ℤ) :
    DependsOnAxes (chartAxes n) (localDerivs l (f n labels)) := by
  intro v w h
  ext I
  rw [localDerivs_coeff,localDerivs_coeff]
  exact formCoordinateDerivs_dependsOn _ l _ (fun v w h => congrArg (fun F : Gr ℝ => F I) (hf n labels v w h)) v w h

omit [Group G] in
theorem localDerivs_zero_outside {f : ChartFamily G} (hf : chartFiniteDependence f) (n : ℕ)
    (labels : Fin (n+1)→G) (l : List ℤ) (h : ∃ i∈l,i∉chartAxes n) :
    localDerivs l (f n labels) = 0 := by
  funext v; ext I
  rw [localDerivs_coeff,formCoordinateDerivs_zero_outside _ _ _ (fun v w hv => congrArg (fun F : Gr ℝ => F I) (hf n labels v w hv)) h]
  rfl

theorem motionDerivative_bound_from_forgetLast {n : ℕ} (g : ChartFamily G) (hs : chartSmooth g)
    (ha : chartFiniteAxes g) (hd : chartFiniteDependence g)
    (labels : Fin (n+1)→G) (v : Fin n→ℝ) (l : List ℤ)
    (hforget : ∀ I, formCoordinateDerivs l (fun z => g (n+1) (Fin.snoc labels 1) z I)
      (update (cutCoordinates v) (n:ℤ) 0) =
      formCoordinateDerivs l (fun z => g n labels z I) (update (cutCoordinates v) (n:ℤ) 0))
    (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ I, |formCoordinateDerivs l (fun z =>
      motionVertical (chartAxes n) (n:ℤ) (g (n+1) (Fin.snoc labels 1)) z I)
      (update (cutCoordinates v) (n:ℤ) 0)|  ≤  B) :
    ∀ I, |formCoordinateDerivs l (fun z => Gr.interior (chartAxes n) (g n labels z) I) (cutCoordinates v)|  ≤  B := by
  intro I
  rw [← localDerivs_coeff,localDerivs_interior l (chartAxes n) _ (hs n labels)]
  by_cases hl : ∀ i∈l,i∈chartAxes n
  · have hj : ∀ i∈l,i ≠ (n:ℤ) := by
      intro i hi h
      have hh := hl i hi
      rw [h] at hh
      simp [chartAxes] at hh
    have hnew : localDerivs l (g (n+1) (Fin.snoc labels 1)) (update (cutCoordinates v) (n:ℤ) 0) =
      localDerivs l (g n labels) (cutCoordinates v) := by
      ext J
      rw [localDerivs_coeff,hforget,← localDerivs_coeff]
      have e := localDerivs_finiteDependence hd n labels l (update (cutCoordinates v) (n:ℤ) 0) (cutCoordinates v) (by
        intro i hi
        rw [update_of_ne (show i ≠ (n:ℤ) from fun he => by simp [he,chartAxes] at hi)])
      exact congrArg (fun x : Gr ℝ => x J) e
    have hb := hbound I
    rw [← localDerivs_coeff,localDerivs_motionVertical_other _ _ l hj _ (hs _ _)] at hb
    have he := motionVertical_zero_eq_full (localDerivs l (g (n+1) (Fin.snoc labels 1))) (cutCoordinates v)
      (localDerivs l (g n labels) (cutCoordinates v)) (localDerivs_finiteAxes ha n labels l _) hnew
    rw [he] at hb
    simpa [Gr.neg_apply] using hb
  · have h : ∃ i∈l,i∉chartAxes n := by
      by_contra hn
      apply hl
      intro i hi
      by_contra hi'; exact hn ⟨i,hi,hi'⟩
    rw [localDerivs_zero_outside hd n labels l h]
    change |Gr.interior (chartAxes n) (0:Gr ℝ) I|≤B
    simpa using hB

theorem regular_fullContractions_derivBound (R : RegularPathConnection G) :
    ∀ s : ℕ, ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ n labels (v : Fin n→ℝ), validCutCoordinates v →
      ∀ l : List ℤ, l.length=s → ∀ I,
        |formCoordinateDerivs l (fun z => Gr.interior (chartAxes n) ((R.connection τ).form n labels z) I) (cutCoordinates v)| ≤ B  ∧ 
        |formCoordinateDerivs l (fun z => Gr.interior (chartAxes n) (Gr.d ((R.connection τ).form n labels) z) I) (cutCoordinates v)| ≤ B := by
  intro s
  obtain ⟨B,hB,h⟩ := R.uniformMotionDerivs s
  obtain ⟨a,b,ha,hab,hb,hcompat⟩ := R.interiorSupport
  refine ⟨B,hB,?_⟩
  intro τ n labels v hv l hl I
  let f : ChartFamily G := (R.connection τ).form
  let w : Fin (n+1)→ℝ := Fin.snoc v 0
  have hw : validCutCoordinates w := by
    refine ⟨?_,?_⟩
    · intro i k hik
      induction k using Fin.lastCases with
      | last =>
        simp only [w,Fin.snoc_last]
        induction i using Fin.lastCases  <;> simp [hv.2]
      | cast k =>
        induction i using Fin.lastCases with
        | last =>
          change n ≤ k.val at hik
          exact (not_le_of_gt k.isLt hik).elim
        | cast i => simpa [w] using hv.1 (show i ≤ k by exact hik)
    · intro i
      induction i using Fin.lastCases  <;> simp [w,hv.2]
  have hs : chartSmooth f := fun n labels => Gr.GCD.oneForm ((R.connection τ).smooth n labels)
  have hnew : b < w (Fin.last n) := by simpa [w] using hb
  have hlabels : (fun i : Fin (n+1) => (Fin.snoc labels (1:G) : Fin (n+2)→G) i.castSucc)=labels := by funext i; simp
  have hcoords : cutCoordinates w = update (cutCoordinates v) (n:ℤ) 0 := cutCoordinates_snoc_zero v
  constructor
  · apply motionDerivative_bound_from_forgetLast f hs (R.finiteAxes τ) (R.finiteDependence τ) labels v l _ B hB _ I
    · intro J
      rw [← hcoords]
      simpa [hlabels] using forgetLast_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) (Fin.snoc labels 1) J l w hw hnew
    · intro J
      exact (h τ n labels v hv 0 le_rfl J l hl).2.1
  · let g : ChartFamily G := fun n labels => Gr.d (f n labels)
    have hg : chartSmooth g := fun n labels => (hs n labels).d (by simp)
    apply motionDerivative_bound_from_forgetLast g hg (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ))
      (chartFiniteDependence_d (R.finiteDependence τ)) labels v l _ B hB _ I
    · intro J
      rw [← hcoords]
      simpa [hlabels,g] using forgetLast_d_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) (Fin.snoc labels 1) J l w hw hnew
    · intro J
      exact (h τ n labels v hv 0 le_rfl J l hl).2.2.2

end Novikov.PathCalculus
