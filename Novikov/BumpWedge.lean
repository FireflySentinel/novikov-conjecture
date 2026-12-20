module

public import Novikov.BumpForm
public import Novikov.CauchyBinet

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix MeasureTheory Set
open Novikov.PathCalculus
open scoped ContDiff

variable {G : Type*} [Group G]

def axisLabelChange {n : ℕ} (labels : Fin (n+1) → G) (g : G) (z : ℤ) : ℝ :=
  if h : 0 ≤ z ∧ z.toNat < n then
    labelValue g (labels (Fin.castSucc (⟨z.toNat,h.2⟩ : Fin n))) -
      labelValue g (labels (Fin.succ (⟨z.toNat,h.2⟩ : Fin n)))
  else 0

def axisDifferential {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (ab : RationalTestInterval) (w : ℤ → ℝ) (z : ℤ) : ℝ :=
  axisLabelChange labels g z * smoothIntervalBump ab.val.1 ab.val.2 (w z)

omit [Group G] in
theorem axisLabelChange_outside {n : ℕ} (labels : Fin (n+1) → G) (g : G) (z : ℤ)
    (hz : z ∉ chartAxes n) : axisLabelChange labels g z=0 := by
  have hn : ¬ (0 ≤ z ∧ z.toNat < n) := by
    intro h
    apply hz
    rw [chartAxes,Finset.mem_Ico]
    omega
  simp [axisLabelChange,hn]

omit [Group G] in
theorem axisDifferential_at_cut {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) (j : Fin n) :
    axisDifferential labels g ab (cutCoordinates v) (j.val:ℤ) =
      cutDifferential labels g ab v j := by
  classical
  simp [axisDifferential,axisLabelChange,labelValue,cutCoordinates,cutDifferential,mul_comm]

def bumpWedge {k : ℕ} (a : Fin k → G × RationalTestInterval) : ChartFamily G :=
  fun _n labels w => ⟨fun I => if h : I.card=k then
    (Matrix.of fun r s : Fin k =>
      axisDifferential labels (a r).1 (a r).2 w (I.orderEmbOfFin h s)).det else 0⟩

omit [Group G] in
theorem bumpWedge_axes {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    chartFiniteAxes (bumpWedge a) := by
  classical
  intro n labels w I hi
  obtain ⟨z,hz,hnz⟩ := Finset.not_subset.mp hi
  simp only [bumpWedge]
  split_ifs with h
  · obtain ⟨j,hj⟩ := (I.orderIsoOfFin h).surjective ⟨z,hz⟩
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro r
    simp only [Matrix.of_apply,show I.orderEmbOfFin h j=z from congrArg Subtype.val hj]
    simp [axisDifferential,axisLabelChange_outside _ _ _ hnz]
  · rfl

omit [Group G] in
theorem bumpWedge_degree {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    chartDegreeBound (bumpWedge a) k := by
  classical
  intro n labels w I hI
  simp only [bumpWedge]
  exact dite_eq_right hI.ne'

theorem CD_finset_prod {ι : Type*} (s : Finset ι) (f : ι → (ℤ → ℝ) → ℝ)
    (hf : ∀ i, Gr.CD ∞ (f i)) : Gr.CD ∞ (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gr.CD.const (n := ∞) (1:ℝ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

omit [Group G] in
theorem bumpWedge_smooth {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    chartSmooth (bumpWedge a) := by
  classical
  intro n labels I
  by_cases h : I.card=k
  · have he : (fun w => bumpWedge a n labels w I) = fun w =>
        ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
          ∏ j : Fin k, axisDifferential labels (a (σ j)).1 (a (σ j)).2 w (I.orderEmbOfFin h j) := by
      funext w
      simp [bumpWedge,h,Matrix.det_apply]
    rw [he]
    apply Gr.CD.sum
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp [hs]
      apply CD_finset_prod
      intro j
      exact (Gr.CD.const _).mul (Gr.CD.comp (smoothIntervalBump_contDiff _ _) (Gr.CD.coord _))
    · simp [hs]
      apply Gr.CD.neg
      apply CD_finset_prod
      intro j
      exact (Gr.CD.const _).mul (Gr.CD.comp (smoothIntervalBump_contDiff _ _) (Gr.CD.coord _))
  · simpa [bumpWedge,h,Gr.coeff] using Gr.CD.const (n := ∞) (0:ℝ)

omit [Group G] in
theorem bumpWedge_finiteDependence {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    chartFiniteDependence (bumpWedge a) := by
  classical
  intro n labels v w hh
  ext I
  by_cases hI : I⊆chartAxes n
  · by_cases hc : I.card=k
    · unfold bumpWedge
      simp only [dite_eq_left hc]
      congr 1
      ext i j
      simp only [Matrix.of_apply,axisDifferential,hh _ (hI (I.orderEmbOfFin_mem hc j))]
    · simp [bumpWedge,hc]
  · rw [bumpWedge_axes a _ _ _ _ hI,bumpWedge_axes a _ _ _ _ hI]

omit [Group G] in
theorem bumpWedge_eval {k : ℕ} (a : Fin k → G × RationalTestInterval) (i : RowIndex G) :
    i.eval (bumpWedge a) = differentialProduct a i := by
  classical
  let I := i.1.2.2
  have hcard := Finset.card_map (axisIndex i.1.1) (s := I)
  by_cases h : I.card=k
  · have h' : i.monomial.card=k := hcard.trans h
    have hm : (fun j : Fin k => (axisIndex i.1.1) (I.orderEmbOfFin h j)) =
        i.monomial.orderEmbOfFin h' :=
      Finset.orderEmbOfFin_unique h' (fun j => Finset.mem_map.mpr
        ⟨_,I.orderEmbOfFin_mem h j,rfl⟩) (by
          intro x y hxy
          change ((I.orderEmbOfFin h x).val:ℤ) < (I.orderEmbOfFin h y).val
          exact_mod_cast (I.orderEmbOfFin h).strictMono hxy)
    have hI : i.1.2.2.card=k := h
    unfold RowIndex.eval bumpWedge differentialProduct
    simp only [dite_eq_left hI,dite_eq_left h']
    congr 1
    ext r s
    simp only [Matrix.of_apply,← hm]
    exact axisDifferential_at_cut _ _ _ _ _
  · have hI : i.1.2.2.card ≠ k := h
    have h' : i.monomial.card ≠ k := fun hc => h (hcard.symm.trans hc)
    simp [RowIndex.eval,bumpWedge,differentialProduct,hI,h']

theorem axisLabelChange_snoc {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (z : ℤ) (hz : z ≠ n) :
    axisLabelChange (Fin.snoc labels (1:G)) g z = axisLabelChange labels g z := by
  classical
  by_cases h : 0 ≤ z ∧ z.toNat < n
  · have h' : 0 ≤ z ∧ z.toNat < n+1 := ⟨h.1,by omega⟩
    simp only [axisLabelChange,dite_eq_left h,dite_eq_left h']
    have ha : (Fin.castSucc (⟨z.toNat,h'.2⟩ : Fin (n+1))) =
        (Fin.castSucc (⟨z.toNat,h.2⟩ : Fin n)).castSucc := Fin.ext rfl
    have hb : (Fin.succ (⟨z.toNat,h'.2⟩ : Fin (n+1))) =
        (Fin.succ (⟨z.toNat,h.2⟩ : Fin n)).castSucc := Fin.ext rfl
    rw [ha,hb,Fin.snoc_castSucc,Fin.snoc_castSucc]
  · have h' : ¬ (0 ≤ z ∧ z.toNat < n+1) := by omega
    rw [axisLabelChange,dite_eq_right h',axisLabelChange,dite_eq_right h]

theorem bumpWedge_zeroFace {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    ChartConnection.ZeroFaceCompatible (bumpWedge a) := by
  classical
  intro n labels
  funext v
  ext I
  simp only [horizontal,evalAtTime,Gr.omitAxis_apply]
  by_cases hI : (n:ℤ) ∈ I
  · rw [ite_eq_left hI,bumpWedge_axes]
    intro hs
    have hh := hs hI
    rw [chartAxes,Finset.mem_Ico] at hh
    exact hh.2.false
  · rw [ite_eq_right hI]
    by_cases hc : I.card=k
    · unfold bumpWedge
      simp only [dite_eq_left hc]
      congr 1
      ext r s
      have hz : I.orderEmbOfFin hc s ≠ (n:ℤ) :=
        fun hz => hI (hz ▸ I.orderEmbOfFin_mem hc s)
      simp [Matrix.of_apply,axisDifferential,axisLabelChange_snoc _ _ _ hz,Function.update_of_ne hz]
    · simp [bumpWedge,hc]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix Set MeasureTheory Filter Topology
open Novikov.PathCalculus
open scoped ContDiff

variable {G : Type*} [Group G]

omit [Group G] in
theorem bumpChart_fderiv {n : ℕ} (labels : Fin (n+1) → G) (g : G) (ab : RationalTestInterval)
    (v z : Fin n → ℝ) :
    fderiv ℝ (fun v => bumpChart labels g ab (cutCoordinates v)) v z =
      ∑ i : Fin n, cutDifferential labels g ab v i * z i := by
  let a (i : Fin n) := labelValue g (labels i.castSucc)-labelValue g (labels i.succ)
  have hcoord (w : Fin n → ℝ) (i : Fin n) : cutCoordinates w (i.val:ℤ)=w i := by
    simp [cutCoordinates]
  have he : (fun v => bumpChart labels g ab (cutCoordinates v)) =
      fun v => labelValue g (labels (Fin.last n))*bumpPrimitive ab 0 +
        ∑ i : Fin n, a i*bumpPrimitive ab (v i) := by
    funext v
    simp [bumpChart,hcoord,a]
  rw [he]
  let D (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
    (a i * smoothIntervalBump ab.val.1 ab.val.2 (v i)) • ContinuousLinearMap.proj i
  have h (i : Fin n) : HasFDerivAt (fun v => a i*bumpPrimitive ab (v i)) (D i) v := by
    have hd : HasFDerivAt (fun w : Fin n → ℝ => w i) (ContinuousLinearMap.proj (R := ℝ) i) v := hasFDerivAt_apply i v
    have hh := ((bumpPrimitive_hasDerivAt ab (v i)).comp_hasFDerivAt (f := fun w : Fin n → ℝ => w i) v
      hd).const_mul (a i)
    simpa [D,smul_smul] using hh
  rw [((HasFDerivAt.fun_sum (fun i _ => h i)).const_add _).fderiv]
  simp only [_root_.sum_apply,D,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  congr 1
  funext i
  simp [cutDifferential,labelValue,a,mul_comm]

omit [Group G] in
theorem bumpChart_differentiable {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (ab : RationalTestInterval) : Differentiable ℝ (fun v : Fin n → ℝ => bumpChart labels g ab (cutCoordinates v)) := by
  have he : (fun v : Fin n → ℝ => bumpChart labels g ab (cutCoordinates v)) =
      fun v => labelValue g (labels (Fin.last n))*bumpPrimitive ab 0 +
        ∑ i : Fin n, (labelValue g (labels i.castSucc)-labelValue g (labels i.succ)) *
          bumpPrimitive ab (v i) := by
    funext v
    simp [bumpChart,cutCoordinates]
  rw [he]
  apply Differentiable.const_add
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.const_mul
  exact (show Differentiable ℝ (bumpPrimitive ab) from fun v => (bumpPrimitive_hasDerivAt ab v).differentiableAt).comp (differentiable_apply i)

theorem chartAxes_map (n : ℕ) :
    chartAxes n = (Finset.univ : Finset (Fin n)).map (axisIndex n) := by
  ext z
  constructor
  · intro hz
    rw [chartAxes,Finset.mem_Ico] at hz
    have h : z.toNat < n := by omega
    exact Finset.mem_map.mpr ⟨⟨z.toNat,h⟩,Finset.mem_univ _,by change (z.toNat:ℤ)=z; omega⟩
  · rintro hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
    rw [chartAxes,Finset.mem_Ico]
    change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) < n
    omega

theorem mapped_orderEmb {n k : ℕ} (I : Finset (Fin n)) (h : I.card=k) :
    (fun j => axisIndex n (I.orderEmbOfFin h j)) =
      (I.map (axisIndex n)).orderEmbOfFin ((Finset.card_map _).trans h) :=
  Finset.orderEmbOfFin_unique _ (fun j => Finset.mem_map.mpr ⟨_, I.orderEmbOfFin_mem h j,rfl⟩)
    (by intro i j hlt
        change ((I.orderEmbOfFin h i).val:ℤ) < (I.orderEmbOfFin h j).val
        exact_mod_cast (I.orderEmbOfFin h).strictMono hlt)

omit [Group G] in
theorem evaluate_bumpWedge {k n : ℕ} (a : Fin k → G × RationalTestInterval)
    (labels : Fin (n+1) → G) (v : Fin n → ℝ) (vectors : Fin k → Fin n → ℝ) :
    evaluateDifferentialForm (bumpWedge a n labels (cutCoordinates v)) vectors =
      (Matrix.of fun r s : Fin k =>
        fderiv ℝ (fun w : Fin n → ℝ => bumpChart labels (a r).1 (a r).2 (cutCoordinates w)) v (vectors s)).det := by
  classical
  let A : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun r j =>
    cutDifferential labels (a r).1 (a r).2 v j
  let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun j s => vectors s j
  have hAB : Matrix.of (fun r s : Fin k =>
        fderiv ℝ (fun w : Fin n → ℝ => bumpChart labels (a r).1 (a r).2 (cutCoordinates w)) v (vectors s)) = A*B := by
    ext r s
    simp [Matrix.mul_apply,A,B,bumpChart_fderiv]
  rw [hAB,det_rect_mul]
  unfold evaluateDifferentialForm
  let f (I : Finset ℤ) : ℝ := if h : I.card=k then
    bumpWedge a n labels (cutCoordinates v) I *
      (Matrix.of fun i j : Fin k => cutCoordinates (vectors j) (I.orderEmbOfFin h i)).det else 0
  let g (I : Finset (Fin n)) : ℝ := if h : I.card=k then
    (chosenMinorLeft A I h).det * (chosenMinorRight B I h).det else 0
  change ∑ I ∈ (chartAxes n).powerset, f I = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, g I
  have hleft : ∑ I ∈ (chartAxes n).powersetCard k, f I = ∑ I ∈ (chartAxes n).powerset, f I := by
    apply Finset.sum_subset
    · intro I hI
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1
    · intro I hI hnot
      have hc : I.card≠k := fun h => hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hI,h⟩)
      exact dite_eq_right hc
  have hright : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, g I =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, g I := by
    apply Finset.sum_subset
    · intro I hI
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1
    · intro I hI hnot
      have hc : I.card≠k := fun h => hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hI,h⟩)
      exact dite_eq_right hc
  rw [← hleft,← hright,chartAxes_map,Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro I hI
  have h : I.card=k := (Finset.mem_powersetCard.mp hI).2
  have h' : (I.map (axisIndex n)).card=k := (Finset.card_map _).trans h
  have he₁ : (Matrix.of fun r s : Fin k =>
      axisDifferential labels (a r).1 (a r).2 (cutCoordinates v)
        ((I.map (axisIndex n)).orderEmbOfFin h' s)) = chosenMinorLeft A I h := by
    ext r s
    rw [← mapped_orderEmb I h]
    exact axisDifferential_at_cut _ _ _ _ _
  have he₂ : (Matrix.of fun r s : Fin k =>
      cutCoordinates (vectors s) ((I.map (axisIndex n)).orderEmbOfFin h' r)) =
      chosenMinorRight B I h := by
    ext r s
    rw [← mapped_orderEmb I h]
    change cutCoordinates (vectors s) ((I.orderEmbOfFin h r).val:ℤ) = vectors s (I.orderEmbOfFin h r)
    simp [cutCoordinates]
  change f (I.map (axisIndex n)) = g I
  simp only [f,g,dite_eq_left h,dite_eq_left h',
    bumpWedge]
  change (Matrix.of fun r s : Fin k => axisDifferential labels (a r).1 (a r).2 (cutCoordinates v)
    ((I.map (axisIndex n)).orderEmbOfFin h' s)).det *
    (Matrix.of fun r s : Fin k => cutCoordinates (vectors s) ((I.map (axisIndex n)).orderEmbOfFin h' r)).det = _
  rw [he₁,he₂]

omit [Group G] in
theorem evaluate_bumpWedge_otherDegree {k n l : ℕ} (a : Fin k → G × RationalTestInterval)
    (labels : Fin (n+1) → G) (v : Fin n → ℝ) (vectors : Fin l → Fin n → ℝ) (hkl : k ≠ l) :
    evaluateDifferentialForm (bumpWedge a n labels (cutCoordinates v)) vectors = 0 := by
  classical
  unfold evaluateDifferentialForm
  apply Finset.sum_eq_zero
  intro I _
  by_cases h : I.card=l
  · have h' : I.card ≠ k := fun h' => hkl (h'.symm.trans h)
    rw [dite_eq_left h]
    have he : bumpWedge a n labels (cutCoordinates v) I=0 := dite_eq_right h'
    rw [he,zero_mul]
  · simp [h]

omit [Group G] in
theorem bumpWedge_compatible {k : ℕ} (a : Fin k → G × RationalTestInterval)
    (s t : ℝ) (hs : ∀ j, s ≤ (a j).2.val.1) (ht : ∀ j, ((a j).2.val.2:ℝ) ≤ t) :
    chartCompatibleOn s t (bumpWedge a) := by
  intro r p q U hU hv he z hz l vectors
  unfold ChartPlot.pullbackValue
  by_cases h : k=l
  · subst l
    rw [evaluate_bumpWedge,evaluate_bumpWedge]
    congr 1
    ext i j
    let F : (Fin p.cuts → ℝ) → ℝ :=
      fun w => bumpChart p.labels (a i).1 (a i).2 (cutCoordinates w)
    let H : (Fin q.cuts → ℝ) → ℝ :=
      fun w => bumpChart q.labels (a i).1 (a i).2 (cutCoordinates w)
    have hF : Differentiable ℝ F := bumpChart_differentiable _ _ _
    have hH : Differentiable ℝ H := bumpChart_differentiable _ _ _
    have hq : F ∘ p.cutMap =ᶠ[𝓝 z] H ∘ q.cutMap := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have h1 := bumpChart_eq_pathTest (cutsToChart p.labels (p.cutMap w) (hv w hw).1) (a i).1 (a i).2
      have h2 := bumpChart_eq_pathTest (cutsToChart q.labels (q.cutMap w) (hv w hw).2) (a i).1 (a i).2
      change F (p.cutMap w) = _ at h1
      change H (q.cutMap w) = _ at h2
      change F (p.cutMap w) = H (q.cutMap w)
      rw [h1,h2]
      exact pathTest_eq_of_eq_on_support _ _ _ _ (fun x hx hy =>
        he w hw (hv w hw).1 (hv w hw).2 x ((hs i).trans hx.le) (hy.trans_le (ht i)))
    have hd := congrArg (fun L : (Fin r → ℝ) →L[ℝ] ℝ => L (vectors j)) (hq.fderiv_eq)
    rw [fderiv_comp z (hF _) (p.smooth.differentiable (by simp) _),
      fderiv_comp z (hH _) (q.smooth.differentiable (by simp) _)] at hd
    exact hd
  · rw [evaluate_bumpWedge_otherDegree a _ _ _ h,evaluate_bumpWedge_otherDegree a _ _ _ h]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix Set MeasureTheory
open Novikov.PathCalculus
open scoped ContDiff

theorem pd_product_coord {k : ℕ} (z : Fin k → ℤ) (f : Fin k → ℝ → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (i : ℤ) (v : ℤ → ℝ) :
    Gr.pd i (fun v => ∏ j : Fin k, f j (v (z j))) v =
      ∑ j : Fin k, (∏ r ∈ (Finset.univ : Finset (Fin k)).erase j, f r (v (z r))) *
        (if z j = i then deriv (f j) (v i) else 0) := by
  classical
  have h (j : Fin k) : HasDerivAt (fun t => f j (Function.update v i t (z j)))
      (if z j=i then deriv (f j) (v i) else 0) (v i) := by
    by_cases hj : z j=i
    · simp only [hj,Function.update_self,ite_true]
      exact (hf j _).hasDerivAt
    · simp only [hj,ite_false,Function.update_of_ne hj]
      exact hasDerivAt_const _ _
  unfold Gr.pd
  have hh := (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => h j)).deriv
  simpa only [Function.update_eq_self,smul_eq_mul] using hh

theorem formCoordinateDerivs_product {k : ℕ} (z : Fin k → ℤ) (hz : Function.Injective z)
    (f : Fin k → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (l : List ℤ) :
    formCoordinateDerivs l (fun v => ∏ j : Fin k, f j (v (z j))) =
      fun v => if ∀ i ∈ l, i ∈ Set.range z then
        ∏ j : Fin k, iteratedDeriv (l.count (z j)) (f j) (v (z j)) else 0 := by
  classical
  induction l with
  | nil => simp [formCoordinateDerivs,iteratedDeriv_zero]
  | cons i l ih =>
    simp only [formCoordinateDerivs,ih]
    by_cases hl : ∀ j ∈ l, j ∈ Set.range z
    · have he : (fun v : ℤ → ℝ => if ∀ j ∈ l, j ∈ Set.range z then
          ∏ j : Fin k, iteratedDeriv (l.count (z j)) (f j) (v (z j)) else 0) =
          (fun v => ∏ j : Fin k, iteratedDeriv (l.count (z j)) (f j) (v (z j))) :=
        funext fun _ => ite_eq_left hl
      rw [he]
      let g (j : Fin k) := iteratedDeriv (l.count (z j)) (f j)
      have hg (j : Fin k) : ContDiff ℝ ∞ (g j) := by
        unfold g
        rw [iteratedDeriv_eq_iterate]
        exact ContDiff.iterate_deriv _ (hf j)
      funext v
      rw [pd_product_coord z g (fun j => (hg j).differentiable (by simp))]
      by_cases hi : i ∈ Set.range z
      · obtain ⟨j,rfl⟩ := hi
        have hh : ∀ a ∈ z j :: l, a ∈ Set.range z := by
          intro a ha
          rcases List.mem_cons.mp ha with ha | ha
          · exact ha ▸ Set.mem_range_self j
          · exact hl a ha
        rw [ite_eq_left hh,Finset.sum_eq_single j]
        · rw [ite_eq_left rfl]
          have hcount (r : Fin k) (hr : r≠j) :
              (z j :: l).count (z r) = l.count (z r) :=
            List.count_cons_of_ne (fun h => hr (hz h.symm))
          have hc : (z j :: l).count (z j)=l.count (z j)+1 := by simp
          rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin k)) _ (Finset.mem_univ j),hc,
            iteratedDeriv_succ]
          congr 1
          apply Finset.prod_congr rfl
          intro r hr
          rw [hcount r ((Finset.mem_erase.mp hr).1)]
        · intro r _ hr
          simp [show z r ≠ z j from fun h => hr (hz h)]
        · simp
      · have hh : ¬ ∀ a ∈ i::l, a ∈ Set.range z := fun h => hi (h i List.mem_cons_self)
        rw [ite_eq_right hh]
        apply Finset.sum_eq_zero
        intro j _
        simp [show z j ≠ i from fun h => hi ⟨j,h⟩]
    · have he : (fun v : ℤ → ℝ => if ∀ j ∈ l, j ∈ Set.range z then
          ∏ j : Fin k, iteratedDeriv (l.count (z j)) (f j) (v (z j)) else 0) =
          (fun _ => 0) := funext fun _ => ite_eq_right hl
      rw [he]
      have hh : ¬ ∀ a ∈ i::l, a ∈ Set.range z := fun h => hl (fun j hj => h j (List.mem_cons_of_mem _ hj))
      funext v
      rw [ite_eq_right hh,Gr.pd_const]

theorem bump_deriv_uniform (ab : RationalTestInterval) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≤ j, ∀ v ≤ 0,
      |iteratedDeriv m (smoothIntervalBump ab.val.1 ab.val.2) v| ≤ C := by
  classical
  have h (m : ℕ) := bumpPrimitive_iterated_bound ab (m+1)
  choose C hC hCb using h
  let B := ∑ m ∈ Finset.range (j+1), C m
  have hsum (m : ℕ) (hm : m ≤ j) : C m ≤ B := by
    exact Finset.single_le_sum (fun i _ => (zero_le_one.trans (hC i))) (Finset.mem_range.mpr (by omega))
  refine ⟨B,(hC 0).trans (hsum 0 (Nat.zero_le _)),? _⟩
  intro m hm v hv
  have hh := hCb m v hv
  rw [iteratedDeriv_succ',show deriv (bumpPrimitive ab) = smoothIntervalBump ab.val.1 ab.val.2 from
      funext fun v => (bumpPrimitive_hasDerivAt _ _).deriv] at hh
  exact hh.trans (hsum m hm)

variable {G : Type*} [Group G]

omit [Group G] in
theorem axisLabelChange_abs_le_one {n : ℕ} (labels : Fin (n+1) → G) (g : G) (z : ℤ) :
    |axisLabelChange labels g z| ≤ 1 := by
  classical
  unfold axisLabelChange
  split_ifs
  · unfold labelValue
    split <;> split <;> norm_num
  · norm_num

omit [Group G] in
theorem bumpWedge_coordinateBound {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    chartCoefficientBound (bumpWedge a) := by
  classical
  intro j
  choose C hC hCb using (fun i : Fin k => bump_deriv_uniform (a i).2 j)
  let M := 1+∑ i, C i
  have hM : 1≤M := by
    unfold M
    have hh : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (zero_le_one.trans (hC i))
    linarith
  have hCM (i : Fin k) : C i ≤ M := by
    unfold M
    have hh := Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i)) (Finset.mem_univ i)
    linarith
  let Q := 1 + (Fintype.card (Equiv.Perm (Fin k)) : ℝ)*M^k
  have hQ : 1≤Q := by
    unfold Q
    have hh : 0 ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ)*M^k := by positivity
    linarith
  refine ⟨Q,by linarith,?_⟩
  intro n labels v hv I l hl
  by_cases hI : I.card=k
  · let z : Fin k → ℤ := I.orderEmbOfFin hI
    let F (σ : Equiv.Perm (Fin k)) (r : Fin k) (x : ℝ) :=
      axisLabelChange labels (a (σ r)).1 (z r) *
        smoothIntervalBump (a (σ r)).2.val.1 (a (σ r)).2.val.2 x
    have hF (σ : Equiv.Perm (Fin k)) (r : Fin k) : ContDiff ℝ ∞ (F σ r) :=
      contDiff_const.mul (smoothIntervalBump_contDiff _ _)
    let P (σ : Equiv.Perm (Fin k)) (w : ℤ → ℝ) := ∏ r : Fin k, F σ r (w (z r))
    let A (σ : Equiv.Perm (Fin k)) (w : ℤ → ℝ) := Equiv.Perm.sign σ • P σ w
    have hA (σ : Equiv.Perm (Fin k)) : Gr.CD ∞ (A σ) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
      · simp [A,hσ,P]
        apply CD_finset_prod
        intro r
        exact Gr.CD.comp (hF σ r) (Gr.CD.coord _)
      · simp [A,hσ,P]
        apply Gr.CD.neg
        apply CD_finset_prod
        intro r
        exact Gr.CD.comp (hF σ r) (Gr.CD.coord _)
    have he : (fun w => bumpWedge a n labels w I) = fun w => ∑ σ, A σ w := by
      funext w
      simp [bumpWedge,hI,Matrix.det_apply,A,P,F,axisDifferential,z]
    rw [he,formCoordinateDerivs_sum Finset.univ l A hA]
    have hbound (σ : Equiv.Perm (Fin k)) :
        |formCoordinateDerivs l (P σ) (cutCoordinates v)| ≤ M^k := by
      unfold P
      rw [formCoordinateDerivs_product z (I.orderEmbOfFin hI).injective (F σ) (hF σ)]
      split_ifs
      · rw [Finset.abs_prod]
        have hp : M^k = ∏ _ : Fin k, M := by simp
        rw [hp]
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro r _
        have hcoord : cutCoordinates v (z r) ≤ 0 := by
          unfold cutCoordinates
          split_ifs with h
          · exact hv.2 _
          · exact le_rfl
        have hcount : l.count (z r) ≤ j := hl ▸ List.count_le_length
        unfold F
        rw [iteratedDeriv_const_mul_field,abs_mul]
        exact ((mul_le_mul (axisLabelChange_abs_le_one _ _ _) (hCb (σ r) _ hcount _ hcoord)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans (hCM _)
      · rw [abs_zero]
        positivity
    have hAs (σ : Equiv.Perm (Fin k)) :
        |formCoordinateDerivs l (A σ) (cutCoordinates v)| ≤ M^k := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
      · simpa [A,hσ] using hbound σ
      · have hneg (l : List ℤ) : formCoordinateDerivs l (fun v => -P σ v) =
          fun v => -formCoordinateDerivs l (P σ) v := by
          have hP : Gr.CD ∞ (P σ) := CD_finset_prod _ _ (fun r => Gr.CD.comp (hF σ r) (Gr.CD.coord _))
          have hs (l : List ℤ) : Gr.CD ∞ (formCoordinateDerivs l (P σ)) := by
            induction l with
            | nil => exact hP
            | cons i l ih => exact ih.pd (by simp) _
          induction l with
          | nil => rfl
          | cons i l ih => simp only [formCoordinateDerivs,ih]; funext v
                           exact Gr.pd_neg _ i v
        simpa [A,hσ,hneg] using hbound σ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => hAs σ).trans ?_)
    calc
      _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ)*M^k := by simp
      _ ≤ Q := by unfold Q; linarith
      _ ≤ Q^(n+1) := le_self_pow₀ hQ (by omega)
  · have he : (fun w => bumpWedge a n labels w I) = fun _ => 0 := by
      funext w
      exact dite_eq_right hI
    rw [he,formCoordinateDerivs_const]
    split <;> simp <;> positivity

def bumpWedgeTest {k : ℕ} (a : Fin k → G × RationalTestInterval) : TestForm G where
  charts := bumpWedge a
  smooth := bumpWedge_smooth a
  finiteAxes := bumpWedge_axes a
  finiteDependence := bumpWedge_finiteDependence a
  degree := ⟨k,bumpWedge_degree a⟩
  compatible := bumpWedge_compatible a (-1) 0
    (fun i => by exact_mod_cast (a i).2.property.1.le)
    (fun i => by exact_mod_cast (a i).2.property.2.2.le)
  leftLocal := by
    have hb (i : Fin k) : 0 < ((a i).2.val.1:ℝ)+1 := by
      have h : (-1:ℝ) < (a i).2.val.1 := by exact_mod_cast (a i).2.property.1
      linarith
    let D : ℝ := 2 + ∑ i : Fin k, 1/(((a i).2.val.1:ℝ)+1)
    have hD : 2 ≤ D := by
      unfold D
      have hsum : 0 ≤ ∑ i : Fin k, 1/(((a i).2.val.1:ℝ)+1) :=
        Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hb i).le
      linarith
    have hDpos : 0<D := by linarith
    refine ⟨1/D,div_pos zero_lt_one hDpos,(div_lt_iff₀ hDpos).mpr (by linarith),
      bumpWedge_compatible a _ _ (fun i => ?_) (fun i => by exact_mod_cast (a i).2.property.2.2.le)⟩
    have hsmall : 1/(((a i).2.val.1:ℝ)+1) ≤ D := by
      have hsum := Finset.single_le_sum (fun j _ => div_nonneg zero_le_one (hb j).le) (Finset.mem_univ i)
      unfold D
      linarith
    have hh : 1/D ≤ ((a i).2.val.1:ℝ)+1 :=
      (div_le_iff₀ hDpos).mpr (by
        have hprod := (div_le_iff₀ (hb i)).mp hsmall
        linarith)
    linarith

  coordinateBound := bumpWedge_coordinateBound a

theorem bumpWedgeTest_eval {k : ℕ} (a : Fin k → G × RationalTestInterval) (i : RowIndex G) :
    i.eval (bumpWedgeTest a).charts = differentialProduct a i :=
  bumpWedge_eval a i

end Novikov.Sampling
