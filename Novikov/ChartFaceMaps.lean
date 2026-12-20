module

public import Novikov.ChartZeroFace
public import Novikov.ChartFaceOperators
public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped NNReal

inductive ChartFace (n : ℕ) where
  | duplicate (j : Fin n)
  | terminal

variable {G : Type*} {n : ℕ}

def ChartFace.cuts (s : ChartFace n) (v : Fin n→ℝ) : Fin (n+1)→ℝ :=
  match s with
  | .duplicate j => duplicateCuts j v
  | .terminal => Fin.snoc v 0

def ChartFace.labels (s : ChartFace n) (labels : Fin (n+1)→G) (g : G) : Fin (n+2)→G :=
  match s with
  | .duplicate j => duplicateLabels j labels g
  | .terminal => Fin.snoc labels g

def ChartFace.hom (s : ChartFace n) : Gr ℝ →+* Gr ℝ :=
  match s with
  | .duplicate j => Gr.push (duplicateReidx j)
  | .terminal => absoluteHorizontalHom n

def ChartFace.extend (s : ChartFace n) : Fin (n+1) :=
  match s with
  | .duplicate j => j.castSucc
  | .terminal => Fin.last n

theorem ChartFace.valid (s : ChartFace n) (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    validCutCoordinates (s.cuts v) := by
  cases s
  · exact duplicateCuts_valid _ hv
  · exact zeroLastPlot_valid (fun _ : Fin (n+1) => ()) () hv

def FaceCompatible (f : ChartFamily G) : Prop :=
  ∀ n (s : ChartFace n) labels g v, validCutCoordinates v →
    s.hom (f (n+1) (s.labels labels g) (cutCoordinates (s.cuts v))) = f n labels (cutCoordinates v)

def ValidAxisSupport (f : ChartFamily G) : Prop :=
  ∀ n labels (v : Fin n→ℝ), validCutCoordinates v → supportedOn (chartAxes n) (f n labels (cutCoordinates v))

theorem FaceCompatible.of_compatible (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f) :
    FaceCompatible f := by
  intro n s labels g v hv
  cases s
  · exact duplicatePlot_coeff _ f hs hf hd hc labels g v hv
  · change absoluteHorizontalHom n (f (n+1) (Fin.snoc labels g) (cutCoordinates (Fin.snoc v 0))) = _
    rw [absoluteHorizontal_omit_supported n _ (hf (n+1) _ _)]
    exact zeroLastPlot_coeff f hs hf hc labels g v hv

theorem ValidAxisSupport.of_finiteAxes {f : ChartFamily G} (hf : chartFiniteAxes f) :
    ValidAxisSupport f := fun n labels v _ => hf n labels (cutCoordinates v)

theorem absoluteHorizontal_identity_supported (n : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes n) f) :
    absoluteHorizontalHom n f = f := by
  apply ringHom_ext_supported (chartAxes n) (absoluteHorizontalHom n) (RingHom.id _) _ _ f hf
  · intro a; exact absoluteHorizontalHom_scalar n a
  · intro i hi
    rw [absoluteHorizontalHom_dv]
    have h : i < (n:ℤ) := (Finset.mem_Ico.mp hi).2
    simp [h]

variable [Group G]

theorem RegularPathConnection.faceCompatible_form (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) :
    FaceCompatible (R.connection τ).form := by
  obtain ⟨a,b,ha,hab,hb,hcompat⟩ := R.interiorSupport
  exact FaceCompatible.of_compatible _ (fun n labels => Gr.GCD.oneForm ((R.connection τ).smooth n labels))
    (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ)

theorem RegularPathConnection.faceCompatible_curvature (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) :
    FaceCompatible (fun n labels => Gr.d ((R.connection τ).form n labels)) := by
  obtain ⟨a,b,ha,hab,hb,hcompat⟩ := R.interiorSupport
  let f : ChartFamily G := (R.connection τ).form
  have hs : chartSmooth f := fun n labels => Gr.GCD.oneForm ((R.connection τ).smooth n labels)
  intro n s labels g v hv
  cases s with
  | duplicate j => exact duplicatePlot_d_coeff j f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) labels g v hv
  | terminal =>
    have hvalid : validCutCoordinates (Fin.snoc v 0) := zeroLastPlot_valid labels g hv
    have hlast : b < (Fin.snoc v 0 : Fin (n+1)→ℝ) (Fin.last n) := by simpa
    have he : Gr.d (f (n+1) (Fin.snoc labels g)) (cutCoordinates (Fin.snoc v 0)) =
        Gr.d (f n labels) (cutCoordinates v) := by
      ext I
      have h := forgetLast_d_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ)
        (Fin.snoc labels g) I [] (Fin.snoc v 0) hvalid hlast
      simp only [formCoordinateDerivs,Fin.snoc_castSucc] at h
      have hz : cutCoordinates v (n:ℤ) = 0 := by simp [cutCoordinates]
      have heq : cutCoordinates (Fin.snoc v 0) = cutCoordinates v := by
        rw [cutCoordinates_snoc_zero,← hz,Function.update_eq_self]
      rw [heq] at h ⊢
      exact h
    change absoluteHorizontalHom n (Gr.d (f (n+1) (Fin.snoc labels g)) (cutCoordinates (Fin.snoc v 0))) = _
    rw [he]
    exact absoluteHorizontal_identity_supported n _ (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) n _ _)

theorem FaceCompatible.O (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) : FaceCompatible ((R.connection τ).O f) := by
  intro n s labels g v hv
  simp only [ChartConnection.O,map_mul]
  rw [R.faceCompatible_curvature τ n s labels g v hv,hf n s labels g v hv]

theorem ValidAxisSupport.O (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : ValidAxisSupport f) : ValidAxisSupport ((R.connection τ).O f) := by
  intro n labels v hv
  exact supportedOn.mul (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) n labels (cutCoordinates v)) (hf n labels v hv)

theorem ChartFace.labels_translate (s : ChartFace n) (labels : Fin (n+1)→G) (g h : G) :
    (fun i => h*s.labels labels g i) = s.labels (fun i => h*labels i) (h*g) := by
  cases s with
  | terminal =>
    funext i
    refine Fin.lastCases ?_ (fun r => ?_) i <;> simp [ChartFace.labels]
  | duplicate j =>
    funext i
    by_cases hi : i=j.succ.castSucc
    · subst i; simp [ChartFace.labels,duplicateLabels]
    · obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hi
      simp [ChartFace.labels,duplicateLabels]

theorem FaceCompatible.translation {f : ChartFamily G} (hf : FaceCompatible f) (h : G) :
    FaceCompatible (translationOperator h f) := by
  intro n s labels g v hv
  simp only [translationOperator,ChartFace.labels_translate]
  exact hf n s (fun i => h⁻¹*labels i) (h⁻¹*g) v hv

theorem ValidAxisSupport.translation {f : ChartFamily G} (hf : ValidAxisSupport f) (h : G) :
    ValidAxisSupport (translationOperator h f) := fun n labels v hv => hf n (fun i => h⁻¹*labels i) v hv

theorem ChartFace.hom_bar (s : ChartFace n) (f : Gr ℝ) :
    s.hom (Gr.bar f) = Gr.bar (s.hom f) := by
  cases s
  · exact (Gr.bar_push _ f).symm
  · exact absoluteHorizontalHom_bar n f

omit [Group G] in
theorem FaceCompatible.parity {f : ChartFamily G} (hf : FaceCompatible f) :
    FaceCompatible (parityOperator f) := by
  intro n s labels g v hv
  simp only [parityOperator_def,ChartFace.hom_bar]
  rw [hf n s labels g v hv]

omit [Group G] in
theorem ValidAxisSupport.parity {f : ChartFamily G} (hf : ValidAxisSupport f) : ValidAxisSupport (parityOperator f) := by
  intro n labels v hv I hI
  simp [parityOperator_def,Gr.bar_apply,hf n labels v hv I hI]

theorem TestForm.faceCompatible (f : TestForm G) : FaceCompatible f.charts :=
  FaceCompatible.of_compatible _ f.smooth f.finiteAxes f.finiteDependence f.compatible


def appendCuts (v : Fin n→ℝ) (u : ℝ≥0) : Fin (n+1)→ℝ :=
  Fin.snoc (fun i => v i-(u:ℝ)) (-(u:ℝ))

theorem duplicateIndex_castSucc_any (j : Fin n) (i : Fin (n+1)) :
    duplicateIndex j.castSucc i.castSucc = (duplicateIndex j i).castSucc := by
  apply Fin.ext
  simp [duplicateIndex]

theorem duplicateIndex_last_castSucc (j : Fin n) :
    duplicateIndex j.castSucc (Fin.last (n+1)) = Fin.last n := by
  apply Fin.ext
  simp [duplicateIndex,show ¬ n+1 ≤ j.val by omega]

theorem duplicateIndex_last_terminal (i : Fin (n+1)) :
    duplicateIndex (Fin.last n) i.castSucc = i := by
  apply Fin.ext
  have h : i.val ≤ n := by omega
  simp [duplicateIndex,h]

theorem duplicateIndex_last_last (n : ℕ) :
    duplicateIndex (Fin.last n) (Fin.last (n+1)) = Fin.last n := by
  apply Fin.ext
  simp [duplicateIndex]

theorem ChartFace.appendCuts (s : ChartFace n) (v : Fin n→ℝ) (u : ℝ≥0) :
    Novikov.PathCalculus.appendCuts (s.cuts v) u =
      duplicateCuts s.extend (Novikov.PathCalculus.appendCuts v u) := by
  cases s with
  | duplicate j =>
    funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [Novikov.PathCalculus.appendCuts,duplicateCuts,ChartFace.extend,duplicateIndex_last_castSucc]
    · simp [Novikov.PathCalculus.appendCuts,duplicateCuts,ChartFace.cuts,ChartFace.extend,duplicateIndex_castSucc_any]
  | terminal =>
    funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp [Novikov.PathCalculus.appendCuts,duplicateCuts,ChartFace.extend,duplicateIndex_last_last]
    · simp only [Novikov.PathCalculus.appendCuts,duplicateCuts,Function.comp_apply,Fin.snoc_castSucc,ChartFace.cuts,ChartFace.extend,duplicateIndex_last_terminal]
      refine Fin.lastCases ?_ (fun j => ?_) r <;> simp

theorem snoc_insertNth {G : Type*} {n : ℕ} (p : Fin (n+1)) (f : Fin n→G) (a b : G) :
    Fin.snoc (α := fun _ => G) (p.insertNth (α := fun _ => G) a f) b = p.castSucc.insertNth (α := fun _ => G) a (Fin.snoc (α := fun _ => G) f b) := by
  funext i
  by_cases hi : i=p.castSucc
  · subst i; simp
  · obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Fin.insertNth_apply_succAbove]
    refine Fin.lastCases ?_ (fun j => ?_) r
    · have he : p.castSucc.succAbove (Fin.last n) = Fin.last (n+1) := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ n; omega)]
        rfl
      rw [he,Fin.snoc_last,Fin.snoc_last]
    · have he : p.castSucc.succAbove j.castSucc = (p.succAbove j).castSucc := by
        by_cases h : j.castSucc < p
        · rw [Fin.succAbove_of_castSucc_lt _ _ (by exact h),Fin.succAbove_of_castSucc_lt _ _ h]
        · rw [Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
          rfl
      rw [he,Fin.snoc_castSucc,Fin.insertNth_apply_succAbove,Fin.snoc_castSucc]

omit [Group G] in
theorem ChartFace.appendLabels (s : ChartFace n) (labels : Fin (n+1)→G) (g h : G) :
    Fin.snoc (s.labels labels g) h = duplicateLabels s.extend (Fin.snoc labels h) g := by
  cases s with
  | duplicate j =>
    unfold ChartFace.labels ChartFace.extend duplicateLabels
    exact snoc_insertNth _ _ _ _
  | terminal =>
    unfold ChartFace.labels ChartFace.extend duplicateLabels
    have he : (Fin.last n).succ.castSucc = (Fin.last (n+1)).castSucc := by rfl
    rw [he]
    change Fin.snoc (α := fun _ => G) (Fin.snoc labels g) h = (Fin.last (n+1)).castSucc.insertNth (α := fun _ => G) g (Fin.snoc (α := fun _ => G) labels h)
    calc
      _ = Fin.snoc (α := fun _ => G) ((Fin.last (n+1)).insertNth (α := fun _ => G) g labels) h := by rw [Fin.insertNth_last']
      _ = _ := snoc_insertNth _ _ _ _

omit [Group G] in
theorem ChartFace.motionHom_terminal (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    absoluteHorizontalHom (n:ℤ) (motionFormHom (chartAxes (n+1)) (n+1:ℕ) f) =
      motionFormHom (chartAxes n) (n:ℤ) (Gr.push (duplicateReidx (Fin.last n)) f) := by
  apply ringHom_ext_supported S ((absoluteHorizontalHom (n:ℤ)).comp (motionFormHom (chartAxes (n+1)) (n+1:ℕ)))
    ((motionFormHom (chartAxes n) (n:ℤ)).comp (Gr.push (duplicateReidx (Fin.last n)))) _ _ f hf
  · intro a; simp [motionFormHom_scalar,absoluteHorizontalHom_scalar]
  · intro i hi
    simp only [RingHom.comp_apply,motionFormHom_dv,Gr.push_dv]
    have hπ : duplicateReidx (Fin.last n) i = if i ≤ (n:ℤ) then i else i-1 := by
      unfold duplicateReidx
      rw [Gr.Reidx.degen_apply]
      simp only [Fin.val_last]
      split_ifs <;> omega
    rw [hπ]
    by_cases h₁ : i=(n+1:ℕ)
    · subst i
      simp [absoluteHorizontalHom_dv]
    · rw [ite_eq_right h₁]
      by_cases h₂ : i=(n:ℤ)
      · subst i; simp [chartAxes,absoluteHorizontalHom_dv]
      · by_cases h₃ : i < (n:ℤ)
        · have hle : i ≤ (n:ℤ) := h₃.le
          rw [ite_eq_left hle]
          by_cases h₄ : 0 ≤ i
          · have hs : i ∈ chartAxes (n+1) := by simp [chartAxes,h₄]; omega
            have ht : i ∈ chartAxes n := by simp [chartAxes,h₄,h₃]
            rw [ite_eq_left hs,ite_eq_right h₂,ite_eq_left ht]
            simp [absoluteHorizontalHom_dv,h₃]
          · have hs : i ∉ chartAxes (n+1) := by simp [chartAxes,h₄]
            have ht : i ∉ chartAxes n := by simp [chartAxes,h₄]
            rw [ite_eq_right hs,ite_eq_right h₂,ite_eq_right ht,absoluteHorizontalHom_dv,ite_eq_left h₃]
        · have hge : (n:ℤ)+1 < i := by omega
          have hs : i ∉ chartAxes (n+1) := by simp [chartAxes]; omega
          have ht : i-1 ∉ chartAxes n := by simp [chartAxes]; omega
          rw [ite_eq_right (by omega : ¬ i ≤ (n:ℤ)),ite_eq_right hs,ite_eq_right (by omega : i-1 ≠ (n:ℤ)),ite_eq_right ht]
          simp [absoluteHorizontalHom_dv,h₃,h₂]


theorem ChartFace.motionHom (s : ChartFace n) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    s.hom (motionFormHom (chartAxes (n+1)) (n+1:ℕ) f) =
      motionFormHom (chartAxes n) (n:ℤ) (Gr.push (duplicateReidx s.extend) f) := by
  cases s with
  | duplicate j => exact duplicate_motionFormHom j S f hf
  | terminal => exact ChartFace.motionHom_terminal S f hf

theorem terminalReidx_unique (n : ℕ) (a : ℤ) : Gr.Reidx.degen n a = (n:ℤ) ↔ a=(n+1:ℕ) := by
  rw [Gr.Reidx.degen_apply]
  split_ifs <;> omega

theorem ChartFace.omit_append (s : ChartFace n) (f : Gr ℝ) :
    s.hom (Gr.omitAxis (n+1:ℕ) f) = Gr.omitAxis n (s.hom f) := by
  cases s with
  | duplicate j => exact push_omitAxis_unique _ _ _ (duplicateReidx_newAxis j) f
  | terminal =>
    change Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n (Gr.omitAxis (n+1:ℕ) f)) =
      Gr.omitAxis n (Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n f))
    rw [Gr.omitAxis_comm, push_omitAxis_unique _ _ _ (terminalReidx_unique n)]

theorem supportedOn_omit {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) (i : ℤ) :
    supportedOn S (Gr.omitAxis i f) := by
  intro I hI
  rw [Gr.omitAxis_apply]
  split_ifs
  · rfl
  · exact hf I hI

theorem ChartFace.ins_append (s : ChartFace n) (S : Finset ℤ) (f : Gr ℝ) (hf : supportedOn S f) :
    s.hom (Gr.ins (n+1:ℕ) f) = Gr.ins n (s.hom f) := by
  cases s with
  | duplicate j => exact push_ins_supported _ _ _ (duplicateReidx_newAxis j) S f hf
  | terminal =>
    change Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n (Gr.ins (n+1:ℕ) f)) =
      Gr.ins n (Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n f))
    rw [Gr.omitAxis_ins_comm (show (n:ℤ) ≠ (n+1:ℕ) by omega)]
    exact push_ins_supported _ _ _ (terminalReidx_unique n) S _ (supportedOn_omit hf _)

theorem push_empty (π : Gr.Reidx) (f : Gr ℝ) : Gr.push π f ∅ = f ∅ := by
  rw [Gr.push_apply,show π.lifts ∅ = {∅} from by ext I; simp [Gr.Reidx.mem_lifts]]
  simp

theorem ChartFace.empty (s : ChartFace n) (f : Gr ℝ) : s.hom f ∅ = f ∅ := by
  cases s
  · exact push_empty _ f
  · change Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n f) ∅ = _
    rw [push_empty]
    simp [Gr.omitAxis_apply]

theorem ChartFace.scalar (s : ChartFace n) (a : ℝ) : s.hom (Gr.scalar a) = Gr.scalar a := by
  cases s
  · exact Gr.push_scalar _ a
  · exact absoluteHorizontalHom_scalar n a

theorem ChartFace.smul (s : ChartFace n) (a : ℝ) (f : Gr ℝ) : s.hom (a • f) = a • s.hom f := by
  have he (f : Gr ℝ) : a • f = Gr.scalar a*f := by ext I; simp [Gr.scalar_mul_apply,Gr.smul_apply]
  rw [he f,map_mul,ChartFace.scalar,← he]

end Novikov.PathCalculus
