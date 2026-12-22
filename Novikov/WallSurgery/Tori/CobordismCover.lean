module

public import Novikov.WallSurgery.Tori.CoverTubes
public import Novikov.WallSurgery.Tori.CoverTarget
public import Novikov.WallSurgery.Tori.CobordismDegree
public import Novikov.WallSurgery.Tori.AlignTarget

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.Wall (OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant appendStab ProjectionBundle
  StableFraming)
open _root_.Novikov.WallSurgery.Even (IsFramingOrientation DegreeOneData)

variable {k n : ℕ} {l : Fin n → ℕ}

theorem continuous_snocHemisphere (ε : ℝ) :
    Continuous fun v : EuclideanSpace ℝ (Fin k) => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i)
      (ε * Real.cos (Real.pi / 2 * ‖v‖))) := by
  have e : ∀ v : EuclideanSpace ℝ (Fin k), ∀ i, Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i =
      Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖v‖) * v i := by
    intro v i
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h' : Real.pi / 2 * ‖v‖ ≠ 0 := mul_ne_zero (by positivity) h
      rw [Real.sinc_of_ne_zero h']
      field_simp
  simp only [e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
  induction m using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul
      continuous_norm))).mul (PiLp.continuous_apply 2 _ i)

theorem continuous_hemisphere : Continuous (hemisphere (k := k)) := by
  have c := continuous_snocHemisphere (k := k) 1
  simp only [one_mul] at c
  exact c

theorem reflectedHemisphere_injOn {v w : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) (h : reflectedHemisphere v = reflectedHemisphere w) : v = w := by
  refine hemisphere_injOn hv hw (PiLp.ext fun m => ?_)
  have c := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z m) h
  induction m using Fin.lastCases with
  | last =>
    simp only [reflectedHemisphere, hemisphere, PiLp.toLp_apply, Fin.snoc_last] at c ⊢
    exact neg_injective c
  | cast i =>
    simp only [reflectedHemisphere, hemisphere, PiLp.toLp_apply, Fin.snoc_castSucc] at c ⊢
    exact c

theorem norm_eq_one_of_hemisphere {v : EuclideanSpace ℝ (Fin k)} (ε : ℝ) (hε : ε * ε = 1) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i)
      (ε * Real.cos (Real.pi / 2 * ‖v‖)))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum]
  have s : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [s, sq ε, hε, one_mul]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h]
    simp
  · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
    exact Real.sin_sq_add_cos_sq _

theorem exists_boundary_lift (hl : ∀ i, l i ≠ 0) {ξ : Coefficient (k + 1) n (equatorBand k)}
    {x : NormalRep ξ} {x' : NormalRep (ξ.cover l)} {pr : C(x'.manifold, x.manifold)}
    (hsq : IsCoverSquare (k + 1 + n) l pr x'.map x.map) {y z : StructureRep k n}
    (hz : IsStructureCover l z y)
    (H : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1))) (Hc : Continuous H)
    (Hn : ∀ v, ‖v‖ ≤ 1 → ‖H v‖ = 1)
    (Hi : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → H v = H w → v = w)
    (S : Set (Target (k + 1) n)) (hS : ∀ q, coverMap l q ∈ S ↔ q ∈ S)
    (i : y.manifold → x.manifold)
    (hi : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i)
    (hr : range i = {p | p ∈ (manifoldModel (k + 1 + n)).boundary x.manifold ∧ x.map p ∈ S})
    (hm : ∀ q, ((x.map (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        H ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧ (x.map (i q)).2 = (y.map q).2) :
    ∃ i' : z.manifold → x'.manifold,
      Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i' ∧
        range i' = {p | p ∈ (manifoldModel (k + 1 + n)).boundary x'.manifold ∧ x'.map p ∈ S} ∧
          ∀ q, ((x'.map (i' q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
              H ((z.map q).1 : EuclideanSpace ℝ (Fin k)) ∧ (x'.map (i' q)).2 = (z.map q).2 := by
  obtain ⟨p, hp⟩ := hz
  have le : ∀ d : Disc k, ‖(d : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := fun d =>
    mem_closedBall_zero_iff.1 d.2
  let Hm : Target k n → Target (k + 1) n := fun w =>
    (discPoint (H (w.1 : EuclideanSpace ℝ (Fin k))), w.2)
  have Hmc : Continuous Hm :=
    (continuous_discPoint.comp (Hc.comp (continuous_subtype_val.comp continuous_fst))).prodMk
      continuous_snd
  have Hv : ∀ w : Target k n, ((Hm w).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      H (w.1 : EuclideanSpace ℝ (Fin k)) := fun w => discPoint_of_le (Hn _ (le _)).le
  have sq : IsCoverLift (manifoldModel (k + n)) (manifoldModel (k + n)) l p (Hm ∘ z.map)
      (Hm ∘ y.map) := by
    refine ⟨hp.1, fun q => ?_, fun a w e => ?_⟩
    · change Hm (y.map (p q)) = coverMap l (Hm (z.map q))
      rw [hp.2.1]
      rfl
    · set w₀ : Target k n := ((y.map a).1, w.2) with hw₀
      have e₀ : y.map a = coverMap l w₀ := Prod.ext rfl (congrArg Prod.snd e :)
      obtain ⟨q, ⟨hq₁, hq₂⟩, hu⟩ := hp.2.2 a w₀ e₀
      have d : (Hm (y.map a)).1 = w.1 := (congrArg Prod.fst e :)
      refine ⟨q, ⟨hq₁, ?_⟩, fun q' hq' => hu q' ⟨hq'.1, ?_⟩⟩
      · change Hm (z.map q) = w
        rw [hq₂]
        exact Prod.ext d rfl
      · have c : Hm (z.map q') = w := hq'.2
        refine Prod.ext (Subtype.ext (Hi _ _ (le _) (le _) ?_)) (congrArg Prod.snd c :)
        have c₂ : ((Hm (z.map q')).1 : EuclideanSpace ℝ (Fin (k + 1))) =
            (w.1 : EuclideanSpace ℝ (Fin (k + 1))) := congrArg (fun t : Target (k + 1) n =>
          (t.1 : EuclideanSpace ℝ (Fin (k + 1)))) c
        rw [Hv] at c₂
        exact c₂.trans (by rw [← d, Hv])
  have sqx : IsCoverLift (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) l pr x'.map
      x.map := ⟨hsq.1, hsq.2.1, hsq.2.2⟩
  have comm : ∀ a, x.map (i a) = (Hm ∘ y.map) a := fun a =>
    Prod.ext (Subtype.ext ((hm a).1.trans (Hv _).symm)) (hm a).2
  obtain ⟨i', h₁, h₂, h₃⟩ := exists_coverLift hl sq sqx hi.contMDiff (Hmc.comp z.map.continuous)
    x'.map.continuous comm
  refine ⟨i', isSmoothEmbedding_coverLift sq sqx hi h₁ h₂ h₃, ?_, fun q => ?_⟩
  · rw [range_coverLift sq sqx comm h₁ h₂, hr]
    have bd := hsq.1.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
    ext q
    change pr q ∈ (manifoldModel (k + 1 + n)).boundary x.manifold ∧ x.map (pr q) ∈ S ↔ _
    rw [hsq.2.1, hS, ← mem_preimage, bd]
    rfl
  · rw [h₂]
    exact ⟨Hv _, rfl⟩

theorem det_scaleFrame_pos (j : ℕ) (hl : ∀ i, l i ≠ 0) :
    0 < LinearMap.det (scaleFrame j l hl : (Fin (j + n) → ℝ) →ₗ[ℝ] (Fin (j + n) → ℝ)) := by
  have e : (scaleFrame j l hl : (Fin (j + n) → ℝ) →ₗ[ℝ] (Fin (j + n) → ℝ)) =
      (appendStab j n).toLinearEquiv.toLinearMap ∘ₗ
        (LinearMap.prodMap LinearMap.id (diagonalScale l hl).toLinearEquiv.toLinearMap ∘ₗ
          (appendStab j n).toLinearEquiv.symm.toLinearMap) := rfl
  have d : (diagonalScale l hl).toLinearEquiv.toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i => (l i : ℝ)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rfl
  rw [e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, d,
    LinearMap.det_toLin', Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (hl i))

theorem stableFraming_eq_coverFraming {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M]
    [IsManifold I ∞ M'] {pr : M' → M} {f' : C(M', Target (k + 1) n)} {f : C(M, Target (k + 1) n)}
    {ξ : ProjectionBundle (Target (k + 1) n)} {s t : ℕ} (h : IsCoverLift I I l pr f' f)
    (F : StableFraming I (ξ.pullback f) t) (F' : StableFraming I ((ξ.pullback (coverMap l)).pullback f') s)
    (A : E ≃L[ℝ] E) (hs : s = t)
    (hF : ∀ q v w u,
      A (F'.toFun q (v, w, u)).1 = (F.toFun (pr q) (mfderiv I I pr q v, w, u ∘ Fin.cast hs.symm)).1 ∧
        (F'.toFun q (v, w, u)).2.1 =
          (F.toFun (pr q) (mfderiv I I pr q v, w, u ∘ Fin.cast hs.symm)).2.1 ∧
        (F'.toFun q (v, w, u)).2.2 ∘ Fin.cast hs.symm =
          (F.toFun (pr q) (mfderiv I I pr q v, w, u ∘ Fin.cast hs.symm)).2.2) :
    F' = hs ▸ coverFraming h F A := by
  subst hs
  refine stableFraming_ext fun q => ContinuousLinearMap.ext fun p => ?_
  obtain ⟨v, w, u⟩ := p
  obtain ⟨h₁, h₂, h₃⟩ := hF q v w u
  refine Prod.ext ?_ (Prod.ext h₂ h₃)
  change _ = A.symm (F.toFun (pr q) (mfderiv I I pr q v, w, u)).1
  refine A.injective ?_
  rw [A.apply_symm_apply]
  exact h₁

theorem isNormalCover_data {j : ℕ} {O : Opens (HandleSphere j)} {d' d : NormalData j n O}
    (h : IsNormalCover l d' d) :
    ∃ (p : d'.2.manifold → d.2.manifold) (_ : IsCoverSquare (j + n) l p d'.2.map d.2.map)
      (hs : d'.2.stab = d.2.stab) (ha : d'.1.bundle.amb = d.1.bundle.amb)
      (hr : d'.1.bundle.rank = d.1.bundle.rank), ∀ q v (w : Fin d.1.bundle.amb → ℝ) u,
        let y' := d'.2.framing.toFun q (v, w ∘ Fin.cast ha, u)
        let y := d.2.framing.toFun (p q)
          (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) p q v, w, u ∘ Fin.cast hs.symm)
        y.1 = scaleCoords l y'.1 ∧ y.2.1 = y'.2.1 ∘ Fin.cast hr.symm ∧
          y.2.2 = y'.2.2 ∘ Fin.cast hs.symm := by
  cases h with
  | mk p hp hs hF => exact ⟨p, hp, hs, rfl, rfl, fun q v w u => hF q v w u⟩

theorem exists_coverNormalData (hl : ∀ i, l i ≠ 0) {ζ : Coefficient (k + 1) n (equatorBand k)}
    (x : NormalRep ζ) :
    ∃ (x' : NormalRep (ζ.cover l)) (pr : C(x'.manifold, x.manifold))
      (_ : IsCoverSquare (k + 1 + n) l pr x'.map x.map),
      ∀ (N : ℕ) (hN : k + 1 + n = N), ∃ (A : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)),
        0 < LinearMap.det (A : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) ∧
          ∃ (pr' : (hN ▸ (⟨x'.manifold, x'.map, x'.stab, x'.framing⟩ :
              NormalMap.{0} (ζ.bundle.pullback (coverMap l)) (k + 1 + n)) :
              NormalMap.{0} (ζ.bundle.pullback (coverMap l)) N).manifold →
            (hN ▸ (⟨x.manifold, x.map, x.stab, x.framing⟩ : NormalMap.{0} ζ.bundle (k + 1 + n)) :
              NormalMap.{0} ζ.bundle N).manifold),
            IsCoverNormalMap l A
              (hN ▸ (⟨x.manifold, x.map, x.stab, x.framing⟩ :
                NormalMap.{0} ζ.bundle (k + 1 + n)) : NormalMap.{0} ζ.bundle N)
              (hN ▸ (⟨x'.manifold, x'.map, x'.stab, x'.framing⟩ :
                NormalMap.{0} (ζ.bundle.pullback (coverMap l)) (k + 1 + n)) :
                NormalMap.{0} (ζ.bundle.pullback (coverMap l)) N) pr' := by
  obtain ⟨x', pr₀, -, -, hcov⟩ := exists_normalCover x l hl
  obtain ⟨p, hp, hs, _, _, hF⟩ := isNormalCover_data hcov
  have hpc : Continuous p := hp.1.contMDiff.continuous
  have sq : IsCoverLift (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) l p x'.map
      x.map := ⟨hp.1, hp.2.1, hp.2.2⟩
  refine ⟨x', ⟨p, hpc⟩, hp, fun N hN => ?_⟩
  subst hN
  refine ⟨scaleFrame (k + 1) l hl, det_scaleFrame_pos (k + 1) hl, p, sq, hs, ?_⟩
  refine stableFraming_eq_coverFraming sq x.framing x'.framing _ hs fun q v w u => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hF q v w u
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

theorem lMap_wallOdd {n m d : ℕ} (ρ : _root_.Novikov.Wall.MatrixRep n m d) :
    ∀ (j i : ℕ) (a : OddLGroup (1 : FreeAbelian n →* ℤˣ) (i + j)),
      ρ.lMap (2 * j + 1) i (wallOdd (FreeAbelian n) j i a) =
        wallOdd (FreeAbelian m) j i (ρ.oddMap (i + j) a)
  | 0, _, _ => rfl
  | j + 1, i, a => by
    have c : ∀ (s t : ℕ) (h : s = t) (x : OddLGroup (1 : FreeAbelian n →* ℤˣ) s),
        ρ.oddMap t (oddCast (FreeAbelian n) h x) = oddCast (FreeAbelian m) h (ρ.oddMap s x) := by
      intro s t h x
      subst h
      rfl
    change ρ.lMap (2 * j + 1) (i + 1) (wallOdd (FreeAbelian n) j (i + 1)
        (oddCast (FreeAbelian n) (Nat.add_right_comm i j 1) a)) =
      wallOdd (FreeAbelian m) j (i + 1)
        (oddCast (FreeAbelian m) (Nat.add_right_comm i j 1) (ρ.oddMap (i + (j + 1)) a))
    rw [lMap_wallOdd ρ j (i + 1), c]
    rfl

theorem transfer_oddWall (hl : ∀ i, l i ≠ 0) {t m : ℕ} (h : m = 2 * t + 1)
    (a : OddLGroup (1 : FreeAbelian n →* ℤˣ) t) :
    transfer l hl m (oddWall (FreeAbelian n) h a) =
      oddWall (FreeAbelian n) h ((transferRep l hl).oddMap t a) := by
  subst h
  have c : ∀ (s u : ℕ) (h : s = u) (x : OddLGroup (1 : FreeAbelian n →* ℤˣ) s),
      (transferRep l hl).oddMap u (oddCast (FreeAbelian n) h x) =
        oddCast (FreeAbelian n) h ((transferRep l hl).oddMap s x) := by
    intro s u h x
    subst h
    rfl
  change (transferRep l hl).lMap (2 * t + 1) 0 (wallOdd (FreeAbelian n) t 0
      (oddCast (FreeAbelian n) (Nat.zero_add t).symm a)) =
    wallOdd (FreeAbelian n) t 0 (oddCast (FreeAbelian n) (Nat.zero_add t).symm
      ((transferRep l hl).oddMap t a))
  rw [lMap_wallOdd, c]

theorem hasObstruction_oddMap {t : ℕ} (ht : 1 ≤ t) (hn : 0 + 1 + n = 2 * t + 1)
    (hl : ∀ i, l i ≠ 0) {ξ : ProjectionBundle (Target (0 + 1) n)}
    {A : (Fin (2 * t + 1) → ℝ) ≃L[ℝ] (Fin (2 * t + 1) → ℝ)}
    (hA : 0 < LinearMap.det (A : (Fin (2 * t + 1) → ℝ) →ₗ[ℝ] (Fin (2 * t + 1) → ℝ)))
    (P : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (0 + 1) n)
      (targetBoundary (0 + 1) n : Set (Target (0 + 1) n)) ξ t (targetChain (0 + 1) n (2 * t)))
    {a : OddLGroup (1 : FreeAbelian n →* ℤˣ) t} (ha : P.HasObstruction a)
    (P' : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (0 + 1) n)
      (targetBoundary (0 + 1) n : Set (Target (0 + 1) n)) (ξ.pullback (coverMap l)) t
      (targetChain (0 + 1) n (2 * t)))
    {p : P'.manifold → P.manifold} (hR : IsCoverNormalMap l A P.toNormalMap P'.toNormalMap p) :
    P'.HasObstruction ((transferRep l hl).oddMap t a) := by
  obtain ⟨Q, hPQ, hQconn, r, M, hM, e⟩ := ha
  obtain ⟨Q', prQ, hQc, hchart, hbord⟩ := exists_coverNormalBordant hl hR hPQ
  have htr := target_transfer (k := 0) (n := n) (N := 2 * t) hn (by omega) hl
    (isPoincarePair_targetChain (j := 0 + 1) (n := n) (N := 2 * t) (by omega) (by omega))
  obtain ⟨e', hf', ho⟩ := exists_degreeOneData_cover hl hA hQc hchart htr Q.degreeOne
    Q.isFramingOrientation
  refine ⟨{ toNormalMap := Q', degreeOne := e', isFramingOrientation := hf' }, hbord,
    isConnectedMap_coverLift hl (p := ⟨prQ, hQc.isCoverLift.isLocalDiffeomorph.contMDiff.continuous⟩)
      hQc.isCoverLift hQconn, r * ∏ i, l i, (transferRep l hl).suMap t r M, ?_, ?_⟩
  · have key : ∀ (s : ℕ) (hs : s = Q.stab), Odd.HasMatrix
        (hs ▸ coverFraming hQc.isCoverLift Q.framing A) e'.orientation (Odd.oddCoordinates t)
          ((transferRep l hl).suMap t r M) := by
      intro s hs
      subst hs
      exact hasMatrix_cover ht hl hQc.isCoverLift hchart Q.framing Q.degreeOne.orientation
        e'.orientation ho M hM
    change Odd.HasMatrix Q'.framing e'.orientation (Odd.oddCoordinates t)
      ((transferRep l hl).suMap t r M)
    rw [hQc.framing_eq]
    exact key _ hQc.stab_eq
  · rw [e]
    exact _root_.Novikov.Wall.MatrixRep.oddMap_mk _ M

theorem Cobordism.cover {n : ℕ} (h : 5 ≤ 0 + n)
    {y y' z z' : StructureRep 0 n} (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)
    (hz : IsStructureCover l z y) (hz' : IsStructureCover l z' y') (c : Cobordism y y')
    {θ : WallL (FreeAbelian n) (0 + n + 1)} (hc : c.HasObstruction θ) :
    ∃ c' : Cobordism z z', c'.HasObstruction (transfer l hl (0 + n + 1) θ) := by
  obtain ⟨t, hd, h', a, ⟨P, hP, hPa⟩, rfl⟩ := hc
  have ht : 1 ≤ t := by omega
  obtain ⟨x', pr, hsq, hdata⟩ := exists_coverNormalData hl c.data.2
  obtain ⟨i, hi, hir, him⟩ := c.lower
  obtain ⟨u, hu, hur, hum⟩ := c.upper
  have refl_eq : ∀ v : EuclideanSpace ℝ (Fin 0), reflectedHemisphere v =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
        (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i)
        ((-1) * Real.cos (Real.pi / 2 * ‖v‖))) := fun v => by
    rw [neg_one_mul]
    rfl
  have hemi_eq : ∀ v : EuclideanSpace ℝ (Fin 0), hemisphere v =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
        (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i)
        (1 * Real.cos (Real.pi / 2 * ‖v‖))) := fun v => by
    rw [one_mul]
    rfl
  obtain ⟨i', hi', hir', him'⟩ := exists_boundary_lift hl hsq hz reflectedHemisphere
    continuous_reflectedHemisphere (fun v _ => by
      rw [refl_eq]
      exact norm_eq_one_of_hemisphere (-1) (by norm_num))
    (fun _ _ => reflectedHemisphere_injOn) (lowerTarget 0 n) (fun _ => Iff.rfl) i hi hir him
  obtain ⟨u', hu', hur', hum'⟩ := exists_boundary_lift hl hsq hz' hemisphere continuous_hemisphere
    (fun v _ => by
      rw [hemi_eq]
      exact norm_eq_one_of_hemisphere 1 (by norm_num))
    (fun _ _ => hemisphere_injOn) (upperTarget 0 n) (fun _ => Iff.rfl) u hu hur hum
  let c' : Cobordism z z' :=
    { data := ⟨c.data.1.cover l, x'⟩
      lower := ⟨i', hi', hir', him'⟩
      upper := ⟨u', hu', hur', hum'⟩ }
  obtain ⟨A, hA, p, hR⟩ := hdata (2 * t + 1) hd
  obtain ⟨e₁, hf₁⟩ := c'.exists_degreeOneData h hd
  let P' : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (0 + 1) n)
      (targetBoundary (0 + 1) n : Set (Target (0 + 1) n)) (c.data.1.bundle.pullback (coverMap l))
      t (targetChain (0 + 1) n (2 * t)) :=
    { toNormalMap := hd ▸ c'.normalMap
      degreeOne := e₁
      isFramingOrientation := hf₁ }
  have key : ∀ (R : NormalMap.{0} c.data.1.bundle (2 * t + 1)) (hR' : R = P.toNormalMap)
      (q : (hd ▸ (⟨x'.manifold, x'.map, x'.stab, x'.framing⟩ :
        NormalMap.{0} (c.data.1.bundle.pullback (coverMap l)) (0 + 1 + n)) :
        NormalMap.{0} (c.data.1.bundle.pullback (coverMap l)) (2 * t + 1)).manifold → R.manifold),
      IsCoverNormalMap l A R P'.toNormalMap q →
        P'.HasObstruction ((transferRep l hl).oddMap t a) := by
    intro R hR' q hq
    subst hR'
    exact hasObstruction_oddMap ht hd hl hA P hPa P' hq
  refine ⟨c', t, hd, h', (transferRep l hl).oddMap t a, ⟨P', rfl, ?_⟩, transfer_oddWall hl h' a⟩
  exact key _ hP.symm p hR

end Novikov.WallSurgery.Tori
