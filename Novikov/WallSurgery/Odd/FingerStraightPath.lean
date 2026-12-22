module

public import Novikov.SmoothCobordism.SphereSum.Move
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.WallSurgery.Even.HomotopyEquivalence
public import Novikov.WallSurgery.Normal.Framed
public import OAI.DifferentialTopology.AvoidancePaths

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology TopologicalSpace
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold)
open Novikov.SmoothCobordism.Whitney Novikov.SmoothCobordism.SphereSum
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)

universe u v

theorem lift_apply_one_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) (α β : C(I,E)) (h0 : α 0 = β 0) (γa γb : C(I,X))
    (ha : ∀ t, p (α t) = γa t) (hb : ∀ t, p (β t) = γb t) (h : γa.HomotopicRel γb {0,1}) :
    α 1 = β 1 := by
  have ea : γa 0 = p (α 0) := (ha 0).symm
  have eb : γb 0 = p (α 0) := by rw [h0]; exact (hb 0).symm
  have key (δ : C(I,E)) (γ : C(I,X)) (e : γ 0 = p (α 0)) (hδ : ∀ t, p (δ t) = γ t)
      (hδ0 : δ 0 = α 0) : δ 1 = cov.liftPath γ (α 0) e 1 := by
    have hc : (δ : I → E) = cov.liftPath γ (α 0) e :=
      cov.eq_of_comp_eq δ.continuous (cov.liftPath γ (α 0) e).continuous
        (funext fun t => (hδ t).trans (congrFun (cov.liftPath_lifts γ (α 0) e) t).symm) 0
        (hδ0.trans (cov.liftPath_zero γ (α 0) e).symm)
    exact congrFun hc 1
  rw [key α γa ea ha rfl,key β γb eb hb h0.symm]
  exact cov.liftPath_apply_one_eq_of_homotopicRel h (α 0) ea eb

theorem exists_lift_isotopy {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    {U : UniversalCover π Y} {M : Type u} [TopologicalSpace M] (φ : C(M, Y)) (h : I → M → M)
    (hc : Continuous fun q : I × M => h q.1 q.2) (h0 : ∀ x, h 0 x = x) :
    ∃ Γ : C(I × Cover U φ, Cover U φ), (∀ t y, (Γ (t,y)).1.1 = h t y.1.1) ∧
      (∀ y, Γ (0,y) = y) ∧ ∀ t (g : π) y, Γ (t,g • y) = g • Γ (t,y) := by
  have cov : IsCoveringMap (Cover.base U φ) :=
    (Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap
  let H : C(I × Cover U φ, M) := ⟨fun q => h q.1 (Cover.base U φ q.2),
    hc.comp (continuous_fst.prodMk ((Cover.base U φ).continuous.comp continuous_snd))⟩
  have H0 (a : Cover U φ) : H (0,a) = Cover.base U φ (ContinuousMap.id _ a) := h0 _
  let Γ := cov.liftHomotopy H (ContinuousMap.id _) H0
  have hl (t : I) (y : Cover U φ) : Cover.base U φ (Γ (t,y)) = h t y.1.1 :=
    congrFun (cov.liftHomotopy_lifts H (ContinuousMap.id _) H0) (t,y)
  have hz (y : Cover U φ) : Γ (0,y) = y := cov.liftHomotopy_zero H (ContinuousMap.id _) H0 y
  refine ⟨Γ,hl,hz,fun t g y => ?_⟩
  have e : (fun s => Γ (s,g • y)) = fun s => g • Γ (s,y) := by
    refine cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
      ((Γ.continuous.comp (continuous_id.prodMk continuous_const)).const_smul g)
      (funext fun s => ?_) 0 ?_
    · change Cover.base U φ (Γ (s,g • y)) = Cover.base U φ (g • Γ (s,y))
      rw [hl]
      exact (hl s y).symm
    · change Γ (0,g • y) = g • Γ (0,y)
      rw [hz,hz]
  exact congrFun e t

theorem pathConnectedSpace_cover_of_isConnectedMap {π : Type} [Group π] {Y : Type v}
    [TopologicalSpace Y] (U : UniversalCover π Y) {M : Type u} [TopologicalSpace M] (φ : C(M, Y))
    (hφ : IsConnectedMap 1 φ) : PathConnectedSpace (Cover U φ) := by
  have hne : Nonempty (Cover U φ) := by
    obtain ⟨e⟩ := (inferInstance : Nonempty U.space)
    have he : IsEmpty (Novikov.SmoothCobordism.HandleSphere 0) := inferInstance
    obtain ⟨g,-⟩ := hφ 0 (Nat.zero_le _)
      ⟨⟨fun z => (he.false z).elim,continuous_of_const fun z => (he.false z).elim⟩,
        ContinuousMap.const _ (U.proj e),fun z => (he.false z).elim⟩
    let m := g ⟨0,mem_closedBall_self zero_le_one⟩
    obtain ⟨e',he'⟩ := U.isQuotientCoveringMap.surjective (φ m)
    exact ⟨⟨(m,e'),he'.symm⟩⟩
  refine ⟨hne,fun a b => ?_⟩
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let γ := PathConnectedSpace.somePath a.1.2 b.1.2
  have h0 (z : Novikov.SmoothCobordism.HandleSphere 1) : z.1 0 = -1 ∨ z.1 0 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp z.2
    rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,
      sq_eq_one_iff] at h
    exact h.symm
  have hS : IsClopen {z : Novikov.SmoothCobordism.HandleSphere 1 | z.1 0 < 0} := by
    have hc : Continuous fun z : Novikov.SmoothCobordism.HandleSphere 1 => z.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    refine ⟨?_,isOpen_lt hc continuous_const⟩
    have e : {z : Novikov.SmoothCobordism.HandleSphere 1 | z.1 0 < 0} =
        {z | z.1 0 ≤ 0} := by
      ext z
      change z.1 0 < 0 ↔ z.1 0 ≤ 0
      rcases h0 z with h | h <;> rw [h] <;> norm_num
    rw [e]
    exact isClosed_le hc continuous_const
  classical
  let s : C(Novikov.SmoothCobordism.HandleSphere 1, M) :=
    ⟨fun z => if z.1 0 < 0 then a.1.1 else b.1.1,by
      refine continuous_if (fun z hz => ?_) continuous_const.continuousOn
        continuous_const.continuousOn
      rw [hS.frontier_eq] at hz
      exact hz.elim⟩
  let D : C(closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, Y) :=
    ⟨fun x => U.proj (γ (projIcc 0 1 zero_le_one ((x.1 0 + 1) / 2))),
      U.proj.continuous.comp (γ.continuous.comp (continuous_projIcc.comp
        ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
          continuous_const).div_const 2)))⟩
  have hD (z : Novikov.SmoothCobordism.HandleSphere 1) : D (sphereToBall z) = φ (s z) := by
    change U.proj (γ (projIcc 0 1 zero_le_one ((z.1 0 + 1) / 2))) =
      φ (if z.1 0 < 0 then a.1.1 else b.1.1)
    rcases h0 z with h | h
    · rw [h,show ((-1:ℝ) + 1) / 2 = 0 by norm_num,projIcc_left,ite_eq_left (by norm_num)]
      exact (congrArg U.proj γ.source).trans a.2.symm
    · rw [h,show ((1:ℝ) + 1) / 2 = 1 by norm_num,projIcc_right,ite_eq_right (by norm_num)]
      exact (congrArg U.proj γ.target).trans b.2.symm
  obtain ⟨h,hs,⟨H⟩⟩ := hφ 1 le_rfl ⟨s,D,hD⟩
  have hn (t : I) : ‖EuclideanSpace.single (0 : Fin 1) (2 * (t:ℝ) - 1)‖ ≤ 1 := by
    rw [PiLp.norm_single,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [t.2.1],by linarith [t.2.2]⟩
  let β : C(I, closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    ⟨fun t => ⟨EuclideanSpace.single 0 (2 * (t:ℝ) - 1),mem_closedBall_zero_iff.mpr (hn t)⟩,by
      refine Continuous.subtype_mk ?_ _
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp ((continuous_single (0 : Fin 1)).comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩
  have hend (t : I) (ht : t = 0 ∨ t = 1) : ∃ z : Novikov.SmoothCobordism.HandleSphere 1,
      sphereToBall z = β t ∧ s z = if t = 0 then a.1.1 else b.1.1 := by
    have hz : ‖EuclideanSpace.single (0 : Fin 1) (2 * (t:ℝ) - 1)‖ = 1 := by
      rw [PiLp.norm_single,Real.norm_eq_abs]
      rcases ht with rfl | rfl
      · norm_num
      · norm_num
    refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr hz⟩,rfl,?_⟩
    change (if (EuclideanSpace.single (0 : Fin 1) (2 * (t:ℝ) - 1)) 0 < 0 then a.1.1
      else b.1.1) = _
    rw [PiLp.ofLp_single,Pi.single_eq_same]
    rcases ht with rfl | rfl
    · rw [ite_eq_left (show 2 * ((0:I):ℝ) - 1 < 0 by norm_num),ite_eq_left rfl]
    · rw [ite_eq_right (show ¬2 * ((1:I):ℝ) - 1 < 0 by norm_num),ite_eq_right one_ne_zero]
  let c : C(I, M) := h.comp β
  have hc0 : c 0 = a.1.1 := by
    obtain ⟨z,hz,e⟩ := hend 0 (Or.inl rfl)
    change h (β 0) = _
    rw [← hz,hs,e,ite_eq_left rfl]
  have hc1 : c 1 = b.1.1 := by
    obtain ⟨z,hz,e⟩ := hend 1 (Or.inr rfl)
    change h (β 1) = _
    rw [← hz,hs,e,ite_eq_right one_ne_zero]
  let pc : C(I, Y) := φ.comp c
  let pγ : C(I, Y) := U.proj.comp γ.toContinuousMap
  have hhom : pc.HomotopicRel pγ {0,1} := by
    have e : D.comp β = pγ := by
      refine ContinuousMap.ext fun t => ?_
      change U.proj (γ (projIcc 0 1 zero_le_one
        (((EuclideanSpace.single (0 : Fin 1) (2 * (t:ℝ) - 1)) 0 + 1) / 2))) = U.proj (γ t)
      rw [PiLp.ofLp_single,Pi.single_eq_same,
        show (2 * (t:ℝ) - 1 + 1) / 2 = t by ring,projIcc_val]
    rw [← e]
    refine ⟨{ toFun := fun w => H (w.1,β w.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (β.continuous.comp continuous_snd))
              map_zero_left := fun t => H.apply_zero _
              map_one_left := fun t => H.apply_one _
              prop' := fun w t ht => ?_ }⟩
    obtain ⟨z,hz,-⟩ := hend t ht
    exact H.prop w (β t) ⟨z,hz⟩
  have e0 : pc 0 = U.proj a.1.2 := (congrArg φ hc0).trans a.2
  have e1 : pγ 0 = U.proj a.1.2 := congrArg U.proj γ.source
  let L := cov.liftPath pc a.1.2 e0
  have hL (t : I) : U.proj (L t) = φ (c t) := congrFun (cov.liftPath_lifts pc a.1.2 e0) t
  have hL1 : L 1 = b.1.2 := by
    have h1 := cov.liftPath_apply_one_eq_of_homotopicRel hhom a.1.2 e0 e1
    have h2 : (γ.toContinuousMap : I → U.space) = cov.liftPath pγ a.1.2 e1 :=
      cov.eq_of_comp_eq γ.continuous (cov.liftPath pγ a.1.2 e1).continuous
        (funext fun t => (congrFun (cov.liftPath_lifts pγ a.1.2 e1) t).symm) 0
        (γ.source.trans (cov.liftPath_zero pγ a.1.2 e1).symm)
    exact h1.trans ((congrFun h2 1).symm.trans γ.target)
  exact ⟨{ toFun := fun t => ⟨(c t,L t),(hL t).symm⟩
           continuous_toFun := (c.continuous.prodMk L.continuous).subtype_mk _
           source' := Subtype.ext (Prod.ext hc0 (cov.liftPath_zero pc a.1.2 e0))
           target' := Subtype.ext (Prod.ext hc1 hL1) }⟩

theorem exists_avoiding_path {k : ℕ} (hk : 0 < k) {π : Type} [Group π] {Y : Type v}
    [TopologicalSpace Y] {U : UniversalCover π Y} (V : CompactManifold.{u} (manifoldModel (2*k+1)))
    (φ : C(V, Y)) [PathConnectedSpace (Cover U φ)] (y₀ y₁ : Cover U φ)
    (h₀ : y₀.1.1 ∈ (manifoldModel (2*k+1)).interior V)
    (h₁ : y₁.1.1 ∈ (manifoldModel (2*k+1)).interior V) {α : Type*} [Countable α]
    (g : α → EuclideanSpace ℝ (Fin k) → ManifoldInterior (manifoldModel (2*k+1)) V)
    (hg : ∀ a, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (2*k+1) → ℝ) ∞ (g a))
    (hg₀ : ∀ a x, g a x ≠ ManifoldInterior.mk y₀.1.1 h₀)
    (hg₁ : ∀ a x, g a x ≠ ManifoldInterior.mk y₁.1.1 h₁) :
    ∃ γ : Path (ManifoldInterior.mk y₀.1.1 h₀) (ManifoldInterior.mk y₁.1.1 h₁),
      (∀ t a x, γ t ≠ g a x) ∧
      ∀ β : C(I, Cover U φ), β 0 = y₀ → (∀ t, (β t).1.1 = (γ t).val) → β 1 = y₁ := by
  have cov : IsCoveringMap (Cover.base U φ) :=
    (Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap
  let γ₀ := PathConnectedSpace.somePath y₀ y₁
  obtain ⟨H,hH0,hHi⟩ := exists_inward_push (k := 2*k) V
  let bump : C(I,I) := ⟨fun s => ⟨(s:ℝ) * (1-s),
    mul_nonneg s.2.1 (sub_nonneg.2 s.2.2),by nlinarith [s.2.1,s.2.2]⟩,by fun_prop⟩
  let c : C(I,V) := (Cover.base U φ).comp γ₀.toContinuousMap
  have hc0 : c 0 = y₀.1.1 := congrArg (Cover.base U φ) γ₀.source
  have hc1 : c 1 = y₁.1.1 := congrArg (Cover.base U φ) γ₀.target
  have hb (s : I) (hs : bump s = 0) : s = 0 ∨ s = 1 := by
    have h : (s:ℝ) * (1-s) = 0 := congrArg Subtype.val hs
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
  have hend (s : I) (hs : s = 0 ∨ s = 1) : bump s = 0 := by
    rcases hs with rfl | rfl
    · exact Subtype.ext (by change (0:ℝ) * (1-0) = 0; ring)
    · exact Subtype.ext (by change (1:ℝ) * (1-1) = 0; ring)
  have hmem (s : I) : H (bump s,c s) ∈ (manifoldModel (2*k+1)).interior V := by
    refine hHi _ _ ?_
    by_cases hs : bump s = 0
    · rcases hb s hs with rfl | rfl
      · exact Or.inr (hc0 ▸ h₀)
      · exact Or.inr (hc1 ▸ h₁)
    · exact Or.inl hs
  let γ' (s : I) : ManifoldInterior (manifoldModel (2*k+1)) V :=
    ManifoldInterior.mk (H (bump s,c s)) (hmem s)
  have hγc : Continuous γ' :=
    ManifoldInterior.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      (H.continuous.comp (bump.continuous.prodMk c.continuous))
  have hγ0 : γ' 0 = ManifoldInterior.mk y₀.1.1 h₀ := by
    refine ManifoldInterior.val_injective ?_
    change H (bump 0,c 0) = y₀.1.1
    rw [hend 0 (Or.inl rfl),hH0,hc0]
  have hγ1 : γ' 1 = ManifoldInterior.mk y₁.1.1 h₁ := by
    refine ManifoldInterior.val_injective ?_
    change H (bump 1,c 1) = y₁.1.1
    rw [hend 1 (Or.inr rfl),hH0,hc1]
  let cγ : C(I,V) := ⟨fun s => (γ' s).val,ManifoldInterior.continuous_val.comp hγc⟩
  have hhom : c.HomotopicRel cγ {0,1} := by
    let μ : C(I × I,I) := ⟨fun w => ⟨(w.1:ℝ) * (bump w.2:ℝ),mul_nonneg w.1.2.1 (bump w.2).2.1,
      (mul_le_of_le_one_left (bump w.2).2.1 w.1.2.2).trans (bump w.2).2.2⟩,by fun_prop⟩
    refine ⟨{ toFun := fun w => H (μ w,c w.2)
              continuous_toFun := H.continuous.comp (μ.continuous.prodMk
                (c.continuous.comp continuous_snd))
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_
              prop' := fun t s hs => ?_ }⟩
    · have h : μ (0,s) = 0 := Subtype.ext (zero_mul _)
      change H (μ (0,s),c s) = c s
      rw [h,hH0]
    · have h : μ (1,s) = bump s := Subtype.ext (one_mul _)
      change H (μ (1,s),c s) = H (bump s,c s)
      rw [h]
    · have h : μ (t,s) = 0 := by
        refine Subtype.ext ?_
        change (t:ℝ) * (bump s:ℝ) = 0
        rw [hend s hs]
        exact mul_zero _
      change H (μ (t,s),c s) = c s
      rw [h,hH0]
  have : Nonempty (ManifoldInterior (manifoldModel (2*k+1)) V) := ⟨γ' 0⟩
  let A : Ambient (Fin (2*k+1) → ℝ) (ManifoldInterior (manifoldModel (2*k+1)) V) :=
    Classical.choice (nonempty_ambient _ _)
  let _ := A.copyRetract
  let f : ℝ → A.Copy := fun t => A.toCopy (γ' (projIcc 0 1 zero_le_one t))
  have hfc : Continuous f := A.continuous_toCopy.comp (hγc.comp continuous_projIcc)
  let Rs : Set A.Copy := ⋃ a, range fun x => A.toCopy (g a x)
  have hR : CountablyParametrized k Rs := by
    refine ⟨range fun a : α =>
      ({ source := EuclideanSpace ℝ (Fin k), map := fun x => A.toCopy (g a x) } :
        ParametrizedMap A.Copy),countable_range _,fun y hy => ?_⟩
    obtain ⟨a,x,rfl⟩ := mem_iUnion.mp hy
    exact ⟨_,⟨a,rfl⟩,x,smoothAt_toCopy_comp A (Eventually.of_forall fun z => (hg a) z),
      (localDim_eq_finrank x).trans_le (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)).le,rfl⟩
  have hf0 : f 0 = A.toCopy (ManifoldInterior.mk y₀.1.1 h₀) := by
    change A.toCopy (γ' (projIcc 0 1 zero_le_one 0)) = _
    rw [projIcc_left,← hγ0]
    rfl
  have hf1 : f 1 = A.toCopy (ManifoldInterior.mk y₁.1.1 h₁) := by
    change A.toCopy (γ' (projIcc 0 1 zero_le_one 1)) = _
    rw [projIcc_right,← hγ1]
    rfl
  have hinj : Injective A.toCopy := (copyHomeomorph A).injective
  have hnot (z) (hz : ∀ a x, g a x ≠ z) : A.toCopy z ∉ Rs := fun h => by
    obtain ⟨a,x,hx⟩ := mem_iUnion.mp h
    exact hz a x (hinj hx)
  have hlift : ∀ᶠ a in compactOpenNhds timeInterval f, ContinuousOn a timeInterval →
      a 0 = f 0 → a 1 = f 1 → ∀ β : C(I, Cover U φ), β 0 = y₀ →
        (∀ t : I, (β t).1.1 = (A.ofCopy (a t)).val) → β 1 = y₁ := by
    let _ : TopologicalSpace (ℝ → A.Copy) :=
      generateFrom (compactOpenSubbasis timeInterval A.Copy)
    let S : Set (ℝ → A.Copy) := {a | ContinuousOn a timeInterval ∧ a 0 = f 0}
    have hof : Continuous A.ofCopy := (copyHomeomorph A).symm.continuous
    have hev : Continuous fun q : I × S => (A.ofCopy (q.2.1 q.1)).val := by
      refine continuous_iff_continuousAt.mpr fun q => ?_
      refine (nhds_basis_opens _).tendsto_right_iff.mpr fun O hO => ?_
      let O' : Set A.Copy := (fun z => (A.ofCopy z).val) ⁻¹' O
      have hO' : IsOpen O' := hO.2.preimage (ManifoldInterior.continuous_val.comp hof)
      have ha : ContinuousOn q.2.1 timeInterval := q.2.2.1
      have hn : q.2.1 ⁻¹' O' ∈ 𝓝[timeInterval] (q.1:ℝ) :=
        ha.continuousWithinAt q.1.2 (hO'.mem_nhds hO.1)
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hn
      let K := closedBall (q.1:ℝ) (ε/2) ∩ timeInterval
      have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_Icc
      have hKm : MapsTo q.2.1 K O' := fun t ht =>
        hball ⟨closedBall_subset_ball (half_lt_self hε) ht.1,ht.2⟩
      have hW : IsOpen {b : ℝ → A.Copy | MapsTo b K O'} :=
        isOpen_generateFrom_of_mem ⟨K,inter_subset_right,O',hK,hO',rfl⟩
      have h1 : ∀ᶠ w : I × S in 𝓝 q, (w.1:ℝ) ∈ ball (q.1:ℝ) (ε/2) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
          (ball_mem_nhds _ (half_pos hε))
      have h2 : ∀ᶠ w : I × S in 𝓝 q, MapsTo w.2.1 K O' :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
          (hW.mem_nhds hKm)
      filter_upwards [h1,h2] with w hw1 hw2
      exact hw2 ⟨ball_subset_closedBall hw1,w.1.2⟩
    let HS : C(I × S, V) := ⟨fun q => (A.ofCopy (q.2.1 q.1)).val,hev⟩
    have H0 (a : S) : HS (0,a) = Cover.base U φ (ContinuousMap.const S y₀ a) := by
      change (A.ofCopy (a.1 0)).val = y₀.1.1
      rw [a.2.2,hf0,A.ofCopy_toCopy]
      rfl
    let G := cov.liftHomotopy HS (ContinuousMap.const S y₀) H0
    have hGl (t : I) (a : S) : Cover.base U φ (G (t,a)) = (A.ofCopy (a.1 t)).val :=
      congrFun (cov.liftHomotopy_lifts HS (ContinuousMap.const S y₀) H0) (t,a)
    have hG0 (a : S) : G (0,a) = y₀ :=
      cov.liftHomotopy_zero HS (ContinuousMap.const S y₀) H0 a
    let Gp (a : S) : C(I, Cover U φ) := ⟨fun t => G (t,a),
      G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    let af : S := ⟨f,hfc.continuousOn,rfl⟩
    have hGf : G (1,af) = y₁ := by
      have h := lift_apply_one_eq cov γ₀.toContinuousMap (Gp af)
        (by change γ₀ 0 = G (0,af); rw [hG0,γ₀.source]) c cγ (fun _ => rfl)
        (fun t => by
          refine (hGl t af).trans ?_
          change (A.ofCopy (A.toCopy (γ' (projIcc 0 1 zero_le_one (t:ℝ))))).val = (γ' t).val
          rw [A.ofCopy_toCopy,projIcc_val]) hhom
      exact h.symm.trans γ₀.target
    obtain ⟨e,he,hee⟩ := cov.isLocalHomeomorph y₁
    have ho : IsOpen {a : S | G (1,a) ∈ e.source} :=
      e.open_source.preimage (G.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨Ω,hΩ,hΩS⟩ := isOpen_induced_iff.mp ho
    have hfΩ : f ∈ Ω := by
      have h : af ∈ (Subtype.val : S → ℝ → A.Copy) ⁻¹' Ω := by
        rw [hΩS]
        change G (1,af) ∈ e.source
        rw [hGf]
        exact he
      exact h
    change ∀ᶠ a in 𝓝 f, _
    filter_upwards [hΩ.mem_nhds hfΩ] with a haΩ hac ha0 ha1 β hβ0 hβ
    let b : S := ⟨a,hac,ha0⟩
    have hb : G (1,b) ∈ e.source := by
      have h : b ∈ (Subtype.val : S → ℝ → A.Copy) ⁻¹' Ω := haΩ
      rw [hΩS] at h
      exact h
    have hGb : G (1,b) = y₁ := by
      refine e.injOn hb he ?_
      rw [← hee]
      refine (hGl 1 b).trans ?_
      change (A.ofCopy (a 1)).val = y₁.1.1
      rw [ha1,hf1,A.ofCopy_toCopy]
      rfl
    have h : (β : I → Cover U φ) = Gp b :=
      cov.eq_of_comp_eq β.continuous (Gp b).continuous
        (funext fun t => (hβ t).trans (hGl t b).symm) 0 (hβ0.trans (hG0 b).symm)
    exact (congrFun h 1).trans hGb
  obtain ⟨a,⟨hs,ha0,ha1,hav⟩,hP⟩ :=
    ((exists_smooth_path_avoiding hR A.localDim_copy (by rw [finrank_fin_fun]; omega)
      isOpen_univ hfc.continuousOn (mapsTo_univ _ _) (hf0 ▸ hnot _ hg₀)
      (hf1 ▸ hnot _ hg₁)).and_eventually hlift).exists
  have hac : ContinuousOn a timeInterval := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hγ : Continuous fun t : I => A.ofCopy (a t) :=
    (copyHomeomorph A).symm.continuous.comp
      (hac.comp_continuous continuous_subtype_val fun t => t.2)
  let γ : Path (ManifoldInterior.mk y₀.1.1 h₀) (ManifoldInterior.mk y₁.1.1 h₁) :=
    { toFun := fun t => A.ofCopy (a t)
      continuous_toFun := hγ
      source' := by
        change A.ofCopy (a 0) = _
        rw [ha0,hf0,A.ofCopy_toCopy]
      target' := by
        change A.ofCopy (a 1) = _
        rw [ha1,hf1,A.ofCopy_toCopy] }
  refine ⟨γ,fun t i x h => ?_,fun β hβ0 hβ => hP hac ha0 ha1 β hβ0 hβ⟩
  refine (hav t.2).2 (mem_iUnion.mpr ⟨i,x,?_⟩)
  have h2 : A.ofCopy (a t) = g i x := h
  change A.toCopy (g i x) = a t
  rw [← h2]
  exact (copyHomeomorph A).apply_symm_apply (a t)

end Novikov.WallSurgery.Odd
