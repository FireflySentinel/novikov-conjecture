module

public import Novikov.SerreClass.Sphere.Grassmann
public import Novikov.HomotopySphere.Framed.Obstruction.Complement
public import Novikov.HomotopySphere.Framed.Obstruction.FreeClass
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Novikov.ThomSpace
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel)

universe u

abbrev ObstructionPlane (n : ℕ) : Type := OrientedPlane (2 * n + 6 + (2 * n + 6)) (3 * n + 9)

theorem nonempty_frame_of_le {q k : ℕ} (h : k ≤ q) : Nonempty (Frame q k) := by
  refine ⟨⟨(1 : Matrix (Fin q) (Fin q) ℝ).submatrix id (Fin.castLE h), ?_⟩⟩
  ext i j
  rw [mul_apply]
  simp [Matrix.one_apply, eq_comm]

def gaussBase (n : ℕ) : ObstructionPlane n :=
  Quotient.mk _ (Classical.choice (nonempty_frame_of_le (by omega : 3 * n + 9 ≤ 2 * n + 6 + (2 * n + 6))))

theorem simplyConnectedSpace_orientedPlane (q k m : ℕ) (hk : 0 < k) (hm : 2 ≤ m)
    (h : q = m + k) : SimplyConnectedSpace (OrientedPlane q k) := by
  subst h
  set p := Novikov.PontryaginDef.planeProjectionMap (m + k) k with hp
  have hfib := Novikov.Serre.isSerreFibration_planeProjection (m + k) k hk
  have : PathConnectedSpace (Frame (m + k) k) :=
    Novikov.PontryaginDef.frame_pathConnected (m + k) k (by omega)
  have : PathConnectedSpace (OrientedPlane (m + k) k) :=
    Quotient.mk_surjective.pathConnectedSpace (f := p) p.continuous
  have : PathConnectedSpace (Novikov.Serre.SO k) :=
    Novikov.Serre.pathConnectedSpace_specialOrthogonal k
  have hsc : SimplyConnectedSpace (Frame (m + k) k) := by
    refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance, fun {x y} γ δ => ?_⟩
    have : Subsingleton (π_ 1 (Frame (m + k) k) x) :=
      Novikov.Serre.subsingleton_pi_one_frame k m hm x
    have : Subsingleton (FundamentalGroup (Frame (m + k) k) x) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := Frame (m + k) k) (x := x)).symm.subsingleton
    have h1 : Path.Homotopic.Quotient.mk (γ.trans δ.symm) =
        Path.Homotopic.Quotient.mk (Path.refl x) :=
      congrArg FundamentalGroup.toPath (Subsingleton.elim (α := FundamentalGroup (Frame (m + k) k) x)
        (FundamentalGroup.fromArrow (Path.Homotopic.Quotient.mk (γ.trans δ.symm)))
        (FundamentalGroup.fromArrow (Path.Homotopic.Quotient.mk (Path.refl x))))
    have h2 := Path.Homotopic.Quotient.eq.1 h1
    have h3 := h2.hcomp (Path.Homotopic.refl δ)
    have h4 : ((γ.trans δ.symm).trans δ).Homotopic γ :=
      (Path.Homotopic.trans_assoc γ δ.symm δ).trans
        (((Path.Homotopic.refl γ).hcomp (Path.Homotopic.symm_trans δ)).trans
          (Path.Homotopic.trans_refl γ))
    exact h4.symm.trans (h3.trans (Path.Homotopic.refl_trans δ))
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun w γ => ?_⟩
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
  change Path (p A) (p A) at γ
  obtain ⟨φ, -⟩ := HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph 0
  obtain ⟨φf⟩ := Novikov.Serre.nonempty_planeFibre (m + k) k A
  have : PathConnectedSpace (Novikov.Serre.Fibre p A) :=
    φf.surjective.pathConnectedSpace φf.continuous
  obtain ⟨g, hg0, hgp⟩ : ∃ g : C(I, Frame (m + k) k), g 0 = A ∧ ∀ t, p (g t) = γ t := by
    obtain ⟨G, hG, hG0⟩ := hfib 0 (ContinuousMap.const _ A)
      ⟨fun z => γ z.2, γ.continuous.comp continuous_snd⟩ (fun _ => γ.source)
    exact ⟨G.comp ⟨fun t => (fun i => Fin.elim0 i, t), by fun_prop⟩, hG0 _, fun t => hG (_, t)⟩
  have h1 : p (g 1) = p A := (hgp 1).trans γ.target
  obtain ⟨δ⟩ := PathConnectedSpace.joined (X := Novikov.Serre.Fibre p A) ⟨g 1, h1⟩
    (Novikov.Serre.fibreBase p A)
  set γ' : Path A (g 1) := ⟨g, hg0, rfl⟩ with hγ'
  set δ' : Path (g 1) A := δ.map continuous_subtype_val with hδ'
  have hnull := SimplyConnectedSpace.paths_homotopic (γ'.trans δ') (Path.refl A)
  have himg := hnull.map p
  have e : ((γ'.trans δ').map p.continuous) =
      γ.trans (Path.refl (p A)) := by
    refine Path.ext (funext fun t => ?_)
    change p ((γ'.trans δ') t) = γ.trans (Path.refl (p A)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · exact hgp _
    · exact (δ _).2
  rw [e] at himg
  exact (Path.Homotopic.trans_refl γ).symm.trans himg

instance (n : ℕ) : SimplyConnectedSpace (ObstructionPlane n) :=
  simplyConnectedSpace_orientedPlane (2 * n + 6 + (2 * n + 6)) (3 * n + 9) (n + 3) (by omega) (by omega)
    (by omega)

structure GaussDatum {m : ℕ} {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ (Fin m → ℝ) H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold J ∞ X] (r q : ℕ) where
  toFun : X → ((Fin m → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin q → ℝ)
  injective : ∀ x, Injective (toFun x)
  continuous_toFun : Continuous fun p : TangentBundle J X × (Fin r → ℝ) =>
    toFun p.1.proj (p.1.2, p.2)

section General

variable {m r q k : ℕ} {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (Fin m → ℝ) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold J ∞ X]

def IsNormalGaussMap (D : GaussDatum J X r q) (γ : X → OrientedPlane q k) : Prop :=
  ∀ x v, (γ x).projection (WithLp.toLp 2 (D.toFun x v)) = 0

def GaussDatum.stabilize (D : GaussDatum J X r q) (e : ℕ) : GaussDatum J X r (q + e) where
  toFun x := (appendEquiv q e : ((Fin q → ℝ) × (Fin e → ℝ)) →L[ℝ] (Fin (q + e) → ℝ)).comp
    ((ContinuousLinearMap.inl ℝ (Fin q → ℝ) (Fin e → ℝ)).comp (D.toFun x))
  injective x a b h := by
    have h1 := (appendEquiv q e).injective h
    exact D.injective x (Prod.mk.inj h1).1
  continuous_toFun := (appendEquiv q e).continuous.comp
    (D.continuous_toFun.prodMk continuous_const)

theorem exists_gaussDatum [T2Space X] [CompactSpace X]
    (h : 2 * m + 1 + r ≤ q) : Nonempty (GaussDatum J X r q) := by
  obtain ⟨L, g, hg, hginj, hgd⟩ := Framed.exists_whitney J X
  obtain ⟨A, -, -, himm⟩ := Framed.exists_perturbation (F := Fin (2 * m + 1) → ℝ)
    (f := fun _ : X => 0) (g := g) contMDiff_const hg (fun x y hxy _ => hginj hxy)
    (fun x v _ hv => hgd x v hv) (by simp) (ε := 1) one_pos
  set f : X → (Fin (2 * m + 1) → ℝ) := fun y => 0 + A (g y) with hf
  have hfs : ContMDiff J 𝓘(ℝ, Fin (2 * m + 1) → ℝ) ∞ f :=
    contMDiff_const.add (A.contMDiff.comp hg)
  obtain ⟨e, he⟩ : ∃ e, q = 2 * m + 1 + r + e := ⟨q - (2 * m + 1 + r), by omega⟩
  subst he
  set E : (((Fin (2 * m + 1) → ℝ) × (Fin r → ℝ)) × (Fin e → ℝ)) →L[ℝ]
      (Fin (2 * m + 1 + r + e) → ℝ) :=
    (appendEquiv (2 * m + 1 + r) e : _ →L[ℝ] _).comp
      (((appendEquiv (2 * m + 1) r : ((Fin (2 * m + 1) → ℝ) × (Fin r → ℝ)) →L[ℝ]
        (Fin (2 * m + 1 + r) → ℝ))).prodMap (ContinuousLinearMap.id ℝ (Fin e → ℝ))) with hE
  have hEinj : Injective E := by
    intro a b hab
    have h1 := (appendEquiv (2 * m + 1 + r) e).injective hab
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext ((appendEquiv (2 * m + 1) r).injective h2) h3
  set df : X → (Fin m → ℝ) →L[ℝ] (Fin (2 * m + 1) → ℝ) := fun x =>
    mfderiv J 𝓘(ℝ, Fin (2 * m + 1) → ℝ) f x with hdf
  set incl : ((Fin (2 * m + 1) → ℝ) × (Fin r → ℝ)) →L[ℝ]
      ((Fin (2 * m + 1) → ℝ) × (Fin r → ℝ)) × (Fin e → ℝ) :=
    ContinuousLinearMap.inl ℝ _ _ with hincl
  refine ⟨⟨fun x => E.comp (incl.comp ((df x).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))),
    fun x => ?_, ?_⟩⟩
  · intro a b hab
    have h1 := hEinj hab
    obtain ⟨h2, h3⟩ := Prod.mk.inj (Prod.mk.inj h1).1
    have h4 : Injective (df x) := (injective_iff_map_eq_zero _).2 fun v hv => himm x v hv
    exact Prod.ext (h4 h2) h3
  · have htm : Continuous fun p : TangentBundle J X => df p.proj p.2 := by
      have h2 := hfs.continuous_tangentMap (mod_cast le_top)
      exact continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (2 * m + 1) → ℝ)).continuous.comp h2)
    exact E.continuous.comp (incl.continuous.comp
      ((htm.comp continuous_fst).prodMk continuous_snd))

end General

section Closed

variable {n r q k : ℕ} (M : OrientedHomotopySphere.{u} n)
  (D : GaussDatum (closedModel n) M.space r q)

def chartInverseDeriv (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ x)

def GaussDatum.chartMatrix (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) :
    Matrix (Fin q) (Fin (n + r)) ℝ :=
  LinearMap.toMatrix' ((D.toFun x).comp
    (((chartInverseDeriv M φ x).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))).comp
      ((appendEquiv n r).symm : (Fin (n + r) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin r → ℝ)))).toLinearMap

variable {M}

theorem injective_chartInverseDeriv {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) {x : M.space}
    (hx : x ∈ φ.source) : Injective (chartInverseDeriv M φ x) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ha : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt h1
  have hb : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hx)).mdifferentiableAt h1
  have hid : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id :=
    Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds (φ.map_source hx))
      fun y hy => φ.right_inv hy
  have hc := mfderiv_comp (I' := closedModel n) (φ x) hb ha
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  change v = mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ (φ.symm (φ x))
    (chartInverseDeriv M φ x v) at hv
  change w = mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ (φ.symm (φ x))
    (chartInverseDeriv M φ x w) at hw
  rw [hv, hw, hvw]

theorem injective_chartMatrix {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) {x : M.space}
    (hx : x ∈ φ.source) : Injective (D.chartMatrix M φ x).mulVec := by
  intro a b h
  unfold GaussDatum.chartMatrix at h
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  have h1 := D.injective x h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact (appendEquiv n r).symm.injective
    (Prod.ext (injective_chartInverseDeriv hφ hx h2) h3)

theorem exists_chartMatrix_mul {φ ψ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) (hpφ : IsPositiveChart M φ)
    (hpψ : IsPositiveChart M ψ) {x : M.space} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ∃ G : Matrix (Fin (n + r)) (Fin (n + r)) ℝ, 0 < G.det ∧
      D.chartMatrix M φ x = D.chartMatrix M ψ x * G := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hm : ContMDiffOn (closedModel n) (closedModel n) ∞ (φ.symm.trans ψ)
      (φ.symm.trans ψ).source :=
    (contMDiffOn_of_mem_maximalAtlas hψ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun _ hz => hz.1) fun _ hz => hz.2
  have hmem : φ x ∈ (φ.symm.trans ψ).source := by
    refine ⟨φ.map_source hx, ?_⟩
    change φ.symm (φ x) ∈ ψ.source
    rwa [φ.left_inv hx]
  have hτ : DifferentiableAt ℝ (φ.symm.trans ψ) (φ x) :=
    ((contMDiffOn_iff_contDiffOn.mp hm).contDiffAt
      ((φ.symm.trans ψ).open_source.mem_nhds hmem)).differentiableAt h1
  set T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ (φ.symm.trans ψ) (φ x) with hT
  have hval : (φ.symm.trans ψ) (φ x) = ψ x := congrArg ψ (φ.left_inv hx)
  have hψd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ψ.symm
      ((φ.symm.trans ψ) (φ x)) := by
    rw [hval]
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hx'))).mdifferentiableAt h1
  have heq : φ.symm =ᶠ[𝓝 (φ x)] ψ.symm ∘ (φ.symm.trans ψ) := by
    filter_upwards [(φ.symm.trans ψ).open_source.mem_nhds hmem] with z hz
    exact (ψ.left_inv hz.2).symm
  have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) (φ x) hψd hτ.mdifferentiableAt
  have hcomp : ∀ v, chartInverseDeriv M φ x v = chartInverseDeriv M ψ x (T v) := by
    intro v
    refine (DFunLike.congr_fun heq.mfderiv_eq v).trans ((DFunLike.congr_fun hc v).trans ?_)
    rw [mfderiv_eq_fderiv, hval]
    rfl
  have hTinj : Injective T := fun v w h => by
    apply injective_chartInverseDeriv hφ hx
    rw [hcomp, hcomp, h]
  have hTdet : T.det ≠ 0 := by
    intro h0
    have h2 : LinearMap.det T.toLinearMap ≠ 0 :=
      ((LinearMap.isUnit_iff_isUnit_det T.toLinearMap).mp
        ((Module.End.isUnit_iff _).mpr ⟨hTinj,
          (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hTinj⟩)).ne_zero
    exact h2 h0
  have hpos : 0 < T.det := det_pos_of_isPositiveChart hpφ hpψ x hx hx' hTdet
  set L : (Fin (n + r) → ℝ) →L[ℝ] (Fin (n + r) → ℝ) :=
    (appendEquiv n r : ((Fin n → ℝ) × (Fin r → ℝ)) →L[ℝ] (Fin (n + r) → ℝ)).comp
      ((T.prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))).comp
        ((appendEquiv n r).symm : (Fin (n + r) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin r → ℝ))) with hL
  refine ⟨LinearMap.toMatrix' L.toLinearMap, ?_, ?_⟩
  · have h2 : L.det = T.det * 1 := by
      rw [hL, det_conj_prodMap_id]
      exact congrArg (T.det * ·) LinearMap.det_id
    rw [mul_one] at h2
    rw [LinearMap.det_toMatrix']
    change 0 < L.det
    rwa [h2]
  · unfold GaussDatum.chartMatrix
    rw [← LinearMap.toMatrix'_comp]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    change D.toFun x (chartInverseDeriv M φ x ((appendEquiv n r).symm v).1,
        ((appendEquiv n r).symm v).2) =
      D.toFun x (chartInverseDeriv M ψ x ((appendEquiv n r).symm (L v)).1,
        ((appendEquiv n r).symm (L v)).2)
    have e : (appendEquiv n r).symm (L v) =
        (T ((appendEquiv n r).symm v).1, ((appendEquiv n r).symm v).2) :=
      (appendEquiv n r).symm_apply_apply _
    rw [e, hcomp]

theorem continuousOn_chartMatrix {T : Type*} [TopologicalSpace T]
    (F : T → GaussDatum (closedModel n) M.space r q)
    (hF : Continuous fun p : T × (TangentBundle (closedModel n) M.space × (Fin r → ℝ)) =>
      (F p.1).toFun p.2.1.proj (p.2.1.2, p.2.2))
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) :
    ContinuousOn (fun p : T × M.space => (F p.1).chartMatrix M φ p.2) (univ ×ˢ φ.source) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have htm := (contMDiffOn_symm_of_mem_maximalAtlas hφ).continuousOn_tangentMapWithin
    (mod_cast le_top) φ.open_target.uniqueMDiffOn
  have hsec : ∀ v : Fin n → ℝ, ContinuousOn
      (fun x => (⟨x, chartInverseDeriv M φ x v⟩ : TangentBundle (closedModel n) M.space))
      φ.source := by
    intro v
    set e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ) with he
    have hpair : ContinuousOn (fun x => e.symm (φ x, v)) φ.source :=
      e.symm.continuous.comp_continuousOn (φ.continuousOn.prodMk continuousOn_const)
    have h2 := htm.comp hpair fun x hx => show φ x ∈ φ.target from φ.map_source hx
    refine h2.congr fun x hx => ?_
    have h3 : mfderivWithin 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm φ.target (φ x) =
        mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ x) :=
      mfderivWithin_of_isOpen φ.open_target (φ.map_source hx)
    refine TotalSpace.ext (φ.left_inv hx).symm (heq_of_eq ?_)
    exact (DFunLike.congr_fun h3 v).symm
  have hentry : ∀ (v : Fin n → ℝ) (w : Fin r → ℝ), ContinuousOn
      (fun p : T × M.space => (F p.1).toFun p.2 (chartInverseDeriv M φ p.2 v, w))
      (univ ×ˢ φ.source) := by
    intro v w
    have h2 : ContinuousOn (fun p : T × M.space =>
        (p.1, ((⟨p.2, chartInverseDeriv M φ p.2 v⟩ : TangentBundle (closedModel n) M.space), w)))
        (univ ×ˢ φ.source) :=
      continuous_fst.continuousOn.prodMk (((hsec v).comp continuous_snd.continuousOn
        fun p hp => hp.2).prodMk continuousOn_const)
    exact hF.comp_continuousOn h2
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
  have h := (continuous_apply a).comp_continuousOn
    (hentry ((appendEquiv n r).symm (Pi.single i 1)).1 ((appendEquiv n r).symm (Pi.single i 1)).2)
  refine h.congr fun p _ => ?_
  unfold GaussDatum.chartMatrix
  rw [LinearMap.toMatrix'_apply]
  rfl

variable (M)

def positiveChart (hn : 1 ≤ n) (x : M.space) : OpenPartialHomeomorph M.space (Fin n → ℝ) :=
  (exists_isPositiveChart hn M x).choose

theorem positiveChart_spec (hn : 1 ≤ n) (x : M.space) :
    positiveChart M hn x ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space ∧
      x ∈ (positiveChart M hn x).source ∧ IsPreconnected (positiveChart M hn x).source ∧
        IsPositiveChart M (positiveChart M hn x) :=
  (exists_isPositiveChart hn M x).choose_spec

variable {M}

def GaussDatum.gaussPlane (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (x : M.space) :
    OrientedPlane q k :=
  orientedComplement h hk (D.chartMatrix M (positiveChart M hn x) x)
    (injective_chartMatrix D (positiveChart_spec M hn x).1 (positiveChart_spec M hn x).2.1)

theorem gaussPlane_eq (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k)
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) (hpφ : IsPositiveChart M φ)
    {x : M.space} (hx : x ∈ φ.source) :
    D.gaussPlane hn h hk x =
      orientedComplement h hk (D.chartMatrix M φ x) (injective_chartMatrix D hφ hx) := by
  obtain ⟨h1, h2, -, h3⟩ := positiveChart_spec M hn x
  obtain ⟨G, hG, e⟩ := exists_chartMatrix_mul D h1 hφ h3 hpφ h2 hx
  have hi : Injective (D.chartMatrix M φ x * G).mulVec := by
    rw [← e]
    exact injective_chartMatrix D h1 h2
  refine Eq.trans ?_ (orientedComplement_mul h hk (injective_chartMatrix D hφ hx) hG hi)
  unfold GaussDatum.gaussPlane
  congr 1

theorem continuous_gaussPlane_family {T : Type*} [TopologicalSpace T]
    (F : T → GaussDatum (closedModel n) M.space r q)
    (hF : Continuous fun p : T × (TangentBundle (closedModel n) M.space × (Fin r → ℝ)) =>
      (F p.1).toFun p.2.1.proj (p.2.1.2, p.2.2))
    (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) :
    Continuous fun p : T × M.space => (F p.1).gaussPlane hn h hk p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨hφ, hx₀, -, hpφ⟩ := positiveChart_spec M hn p₀.2
  set φ := positiveChart M hn p₀.2 with hφd
  set U : Set (T × M.space) := univ ×ˢ φ.source with hU
  have hUo : IsOpen U := isOpen_univ.prod φ.open_source
  have hm : Continuous fun p : U => (F p.1.1).chartMatrix M φ p.1.2 :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_chartMatrix F hF hφ)
  have hc := continuous_orientedComplement h hk (fun p : U => (F p.1.1).chartMatrix M φ p.1.2) hm
    fun p => injective_chartMatrix (F p.1.1) hφ p.2.2
  have hres : Continuous fun p : U => (F p.1.1).gaussPlane hn h hk p.1.2 :=
    hc.congr fun p => (gaussPlane_eq (F p.1.1) hn h hk hφ hpφ p.2.2).symm
  have hp₀ : p₀ ∈ U := ⟨mem_univ _, hx₀⟩
  exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨p₀, hp₀⟩ : U))).mp
    hres.continuousAt

def GaussDatum.gaussMap (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) :
    C(M.space, OrientedPlane q k) :=
  ⟨D.gaussPlane hn h hk, (continuous_gaussPlane_family (T := Unit) (fun _ => D)
    (D.continuous_toFun.comp continuous_snd) hn h hk).comp
      (continuous_const.prodMk continuous_id : Continuous fun x : M.space => ((), x))⟩

theorem homotopic_gaussMap_of_family (F : I → GaussDatum (closedModel n) M.space r q)
    (hF : Continuous fun p : I × (TangentBundle (closedModel n) M.space × (Fin r → ℝ)) =>
      (F p.1).toFun p.2.1.proj (p.2.1.2, p.2.2))
    (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) :
    ContinuousMap.Homotopic ((F 0).gaussMap hn h hk) ((F 1).gaussMap hn h hk) :=
  ⟨⟨⟨fun p => (F p.1).gaussPlane hn h hk p.2, continuous_gaussPlane_family F hF hn h hk⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

def pairDatum (D₀ D₁ : GaussDatum (closedModel n) M.space r q) (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    GaussDatum (closedModel n) M.space r (q + q) where
  toFun x := (appendEquiv q q : ((Fin q → ℝ) × (Fin q → ℝ)) →L[ℝ] (Fin (q + q) → ℝ)).comp
    ((a • D₀.toFun x).prod (b • D₁.toFun x))
  injective x v w h := by
    have h1 := (appendEquiv q q).injective h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    rcases hab with ha | hb
    · exact D₀.injective x (smul_right_injective _ ha h2)
    · exact D₁.injective x (smul_right_injective _ hb h3)
  continuous_toFun := (appendEquiv q q).continuous.comp
    ((D₀.continuous_toFun.const_smul a).prodMk (D₁.continuous_toFun.const_smul b))

theorem homotopic_gaussMap_stabilize (D₀ D₁ : GaussDatum (closedModel n) M.space r q)
    (hn : 1 ≤ n) (h : n + r + k = q + q) (hk : 0 < k) :
    ContinuousMap.Homotopic ((D₀.stabilize q).gaussMap hn h hk)
      ((D₁.stabilize q).gaussMap hn h hk) := by
  set c : I → ℝ := fun t => Real.cos (Real.pi / 2 * t) with hc
  set s : I → ℝ := fun t => Real.sin (Real.pi / 2 * t) with hs
  have hcc : Continuous c := Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
  have hsc : Continuous s := Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
  have hcs : ∀ t, c t ≠ 0 ∨ s t ≠ 0 := by
    intro t
    by_contra h0
    push Not at h0
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    change s t ^ 2 + c t ^ 2 = 1 at h1
    rw [h0.1, h0.2] at h1
    norm_num at h1
  have hc0 : c 0 = 1 := by simp [hc]
  have hs0 : s 0 = 0 := by simp [hs]
  have hc1 : c 1 = 0 := by simp [hc]
  have hs1 : s 1 = 1 := by simp [hs]
  have hfam : ∀ (A B : GaussDatum (closedModel n) M.space r q) (α β : I → ℝ),
      Continuous α → Continuous β → ∀ hab : ∀ t, α t ≠ 0 ∨ β t ≠ 0,
      ContinuousMap.Homotopic ((pairDatum A B (α 0) (β 0) (hab 0)).gaussMap hn h hk)
        ((pairDatum A B (α 1) (β 1) (hab 1)).gaussMap hn h hk) := by
    intro A B α β hα hβ hab
    refine homotopic_gaussMap_of_family
      (fun t => pairDatum A B (α t) (β t) (hab t)) ?_ hn h hk
    exact (appendEquiv q q).continuous.comp
      (((hα.comp continuous_fst).smul (A.continuous_toFun.comp continuous_snd)).prodMk
        ((hβ.comp continuous_fst).smul (B.continuous_toFun.comp continuous_snd)))
  have h1 := hfam D₀ D₁ c s hcc hsc hcs
  have h2 := hfam D₁ D₁ s c hsc hcc fun t => (hcs t).symm
  have e0 : (pairDatum D₀ D₁ (c 0) (s 0) (hcs 0)) = D₀.stabilize q := by
    unfold pairDatum GaussDatum.stabilize
    congr 1
    funext x
    rw [hc0, hs0, one_smul, zero_smul]
    rfl
  have e1 : (pairDatum D₀ D₁ (c 1) (s 1) (hcs 1)) =
      (pairDatum D₁ D₁ (s 0) (c 0) (hcs 0).symm) := by
    unfold pairDatum
    congr 1
    funext x
    rw [hc1, hs1, hc0, hs0, zero_smul, zero_smul]
  have e2 : (pairDatum D₁ D₁ (s 1) (c 1) (hcs 1).symm) = D₁.stabilize q := by
    unfold pairDatum GaussDatum.stabilize
    congr 1
    funext x
    rw [hc1, hs1, one_smul, zero_smul]
    rfl
  rw [e0, e1] at h1
  rw [e2] at h2
  exact h1.trans h2

theorem nonempty_sphereGaussDatum (M : OrientedHomotopySphere.{u} n) :
    Nonempty (GaussDatum (closedModel n) M.space 3 (2 * n + 6)) :=
  exists_gaussDatum (by omega)

def stableGaussMap [NeZero n] (D : GaussDatum (closedModel n) M.space 3 (2 * n + 6)) :
    C(M.space, ObstructionPlane n) :=
  (D.stabilize (2 * n + 6)).gaussMap (k := 3 * n + 9) (NeZero.one_le) (by omega) (by omega)

def obstructionClass [NeZero n] (M : OrientedHomotopySphere.{u} n)
    (a : C(OnePoint (Fin n → ℝ), M.space)) :
    HomotopyGroup (Fin n) (ObstructionPlane n) (gaussBase n) :=
  freeClass (gaussBase n)
    ((stableGaussMap (Classical.choice (nonempty_sphereGaussDatum M))).comp a)

end Closed

end Novikov.HomotopySphere
