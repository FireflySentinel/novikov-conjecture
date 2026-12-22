module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.HomotopySphere.EvenSurgery.Closing.Capped
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingBott
public import Novikov.IntersectionWitt
public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.EvenSurgery.Closing.CappedBoundary
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingTotal
public import Novikov.HomotopySphere.EvenSurgery.Closing.NormalGauss
public import Novikov.HomotopySphere.EvenSurgery.Closing.CollapseInjective
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Signature
public import Novikov.GaussMapSignature
public import Novikov.LinearClassifying
public import Novikov.SerreClass.GrassmannPontryagin

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem exists_capped_signature_ne_zero (j s' : ℕ) (hs : 0 < 4 * j + 3)
    (S : OrientedHomotopySphere.{0} (4 * j + 3))
    (e : S.space ≃ₘ⟮closedModel (4 * j + 3), 𝓡 (4 * j + 3)⟯ HandleSphere (4 * j + 3 + 1))
    (V : CompactManifold.{0} (manifoldModel (4 * j + 3 + 1))) [ConnectedSpace V]
    (β : BoundaryParametrization S.toCompactManifold V)
    (κ : S.space × EuclideanHalfSpace 1 → V)
    (hκ : IsSmoothOpenEmbedding ((closedModel (4 * j + 3)).prod (𝓡∂ 1))
      (manifoldModel (4 * j + 3 + 1)) κ)
    (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x)
    (F : StableFraming (manifoldModel (4 * j + 3 + 1)) (nullBundle V) s')
    (ν : (u : HandleSphere (4 * j + 3 + 1)) →
      TangentSpace (manifoldModel (4 * j + 3 + 1)) (β.toFun (e.symm u)))
    (hν : IsTransverse (J := manifoldModel (4 * j + 3 + 1))
      (fun u => β.toFun (e.symm u)) ν)
    (hνκ : ∀ u, (show Fin (4 * j + 3 + 1) → ℝ from ν u) =
      mfderiv ((closedModel (4 * j + 3)).prod (𝓡∂ 1)) (manifoldModel (4 * j + 3 + 1)) κ
        (e.symm u, halfLine 0 le_rfl) (0, EuclideanSpace.single 0 1))
    (D : C(HandleSphere (4 * j + 3 + 1),
      Matrix.specialOrthogonalGroup (Fin (4 * j + 3 + 1 + s')) ℝ))
    (hD : MatrixEquivalent (boundaryMatrix F (fun u => β.toFun (e.symm u)) ν)
      fun u => (D u : Matrix (Fin (4 * j + 3 + 1 + s')) (Fin (4 * j + 3 + 1 + s')) ℝ))
    (g : C(OnePoint (Fin (4 * j + 3 + 1) → ℝ),
      OrientedPlane (4 * j + 3 + 1 + s' + (4 * j + 3 + 1 + s')) (4 * j + 3 + 1 + s')))
    (ρ : C(HandleSphere (4 * j + 3 + 1) × I, OnePoint (Fin (4 * j + 3 + 1) → ℝ)))
    (hρ : ∀ x t, ρ (sphereCube (4 * j + 3) hs x, t) = cubeCollapse (4 * j + 3 + 1) (Fin.snoc x t))
    (hg : ∀ u t, g (ρ (u, t)) = clutchPlane (D u) (Real.pi / 2 * (t : ℝ)))
    (hne : ∀ c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1)),
      (∀ i, IsLinearStableCocycle (c i)) → (∀ i, LinearNormalizedPontryagin i (c i)) →
      planeClass c (Nat.le_add_left (4 * j + 3 + 1 + s')
        (4 * j + 3 + 1 + s')) g j ≠ 0) :
    ∃ (N : ClosedOrientedManifold.{0} (4 * (j + 1)))
      (M : CompactManifold.{0} (closedModel (4 * j + 3 + 1))) (_ : M ≃ₜ N.space)
      (d : Disc M), ConnectedSpace M ∧ Nonempty (d.exterior ≃ₜ V) ∧
        IsParallelizable d.exterior ∧ ordinarySignature N ≠ 0 := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn1 : 1 ≤ 4 * j + 3 := by omega
  obtain ⟨M, ι, d, ιs, ιb, ιe, ιr, ικ⟩ := exists_capped_disc hn1 S e V β κ hκ hκ0
  have : Nonempty V := inferInstance
  have : Nonempty M := this.map ι
  obtain ⟨hi, hder⟩ := capped_boundary_compatibility S e V β κ hκ hκ0 ν hνκ ι d ιs ικ
  set i : sphere (0 : EuclideanSpace ℝ (Fin (4 * j + 3 + 1))) 1 → V :=
    fun u => β.toFun (e.symm u) with hi_def
  have Ddet : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (4 * j + 3 + 1))) 1,
      (D u : Matrix (Fin (4 * j + 3 + 1 + s')) (Fin (4 * j + 3 + 1 + s')) ℝ).det = 1 :=
    fun u => (mem_specialOrthogonalGroup_iff.mp (D u).2).2
  obtain ⟨d₀, hd₀⟩ := exists_tubularEmbedding_forall M.carrier (n := 4 * j + 3 + 1)
  obtain ⟨T₀⟩ := hd₀ d₀ le_rfl
  have T₀i : ∀ x, Injective (mfderiv (closedModel (4 * j + 3 + 1)) 𝓘(ℝ, Fin d₀ → ℝ)
      T₀.embed x) := fun x => (T₀.range_mfderiv_embed x).2
  obtain ⟨G₀⟩ := nonempty_gluedFrame d ι ιs ιb i hi F ν hν hder D hD T₀.embed
    T₀.contMDiff_embed T₀i
  obtain ⟨cs', manifold, positive, forward, backward⟩ :=
    G₀.exists_oriented_atlas Ddet ιe ιr hi T₀.contMDiff_embed T₀i
  obtain ⟨z, hz⟩ := @exists_orientedIntegralFundamentalClass (4 * j + 3 + 1)
    (TopCat.of M.carrier) M.hausdorff M.compact cs' positive
  set N : ClosedOrientedManifold.{0} (4 * j + 3 + 1) :=
    { space := TopCat.of M.carrier
      hausdorff := M.hausdorff
      compact := M.compact
      secondCountable := M.secondCountable
      charts := cs'
      fundamentalClass := z
      localOrientation := hz } with hN
  have Nsmooth : IsManifold 𝓘(ℝ, Fin (4 * j + 3 + 1) → ℝ) ∞ N.space := manifold
  have : T2Space N.space := N.hausdorff
  have : CompactSpace N.space := N.compact
  have : Nonempty N.space := ‹Nonempty M›
  have Mconnected : ConnectedSpace M := by
    have cover : (d.toFun '' closedBall 0 1) ∪ range ι = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases m : x ∈ d.toFun '' ball 0 1
      · exact Or.inl (image_mono ball_subset_closedBall m)
      · exact Or.inr (ιr ▸ m)
    have meet : (d.toFun '' closedBall 0 1 ∩ range ι).Nonempty := by
      have b := (baseDirection (4 * j + 3))
      exact ⟨d.toFun (b : EuclideanSpace ℝ (Fin (4 * j + 3 + 1))),
        ⟨_, sphere_subset_closedBall b.2, rfl⟩, i b, hi b⟩
    have disc : IsPreconnected (d.toFun '' closedBall 0 1) :=
      (convex_closedBall _ _).isPreconnected.image _ d.continuous.continuousOn
    have rest : IsPreconnected (range ι) := (isConnected_range ι.continuous).isPreconnected
    have whole : IsPreconnected (univ : Set M) :=
      cover ▸ IsPreconnected.union' meet disc rest
    exact { isPreconnected_univ := whole, toNonempty := inferInstance }
  have : PathConnectedSpace N.space := by
    have : ConnectedSpace N.space := Mconnected
    have : LocallyPathConnectedSpace N.space :=
      ChartedSpace.locallyPathConnectedSpace (Fin (4 * j + 3 + 1) → ℝ) N.space
    exact pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨d₁, hd₁⟩ := exists_tubularEmbedding_forall N.space (n := 4 * j + 3 + 1)
  set k : ℕ := d₁ + 1 with hk
  set Q : ℕ := k + (4 * j + 3 + 1) with hQ
  obtain ⟨T⟩ := hd₁ Q (by omega)
  set f : M → Fin Q → ℝ := T.embed with hf_def
  obtain ⟨fsmooth, fi, frange⟩ := @immersion_of_reoriented M.carrier M.topology (4 * j + 3 + 1) Q M.charts cs' manifold
      forward backward T
  obtain ⟨G⟩ := nonempty_gluedFrame d ι ιs ιb i hi F ν hν hder D hD f fsmooth fi
  obtain ⟨cmap, cin, cout, sρ, jj, jopen, cj, only⟩ :=
    exists_capped_collapse hs d ιe ιr i hi ρ hρ
  have gin : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (4 * j + 3 + 1))) 1,
      g (cmap (d.toFun y)) =
        clutchPlane (D (direction y)) (Real.pi / 2 * (collarProfile ‖y‖ : ℝ)) := fun y hy => by
    rw [cin y hy, hg]
  have gout : ∀ v, g (cmap (ι v)) = basePlane (4 * j + 3 + 1 + s') := fun v => by
    have u := baseDirection (4 * j + 3)
    rw [cout, ← sρ u 0 (Or.inl rfl), hg, Set.Icc.coe_zero, mul_zero, clutchPlane_zero]
  choose c hc hcn using exists_linearNormalizedPontryagin
  have kpos : 0 < k := by omega
  have rank : 4 * j + 3 + 1 + s' + k = Q + s' := by omega
  have kle : k ≤ Q + s' := by omega
  have mle : 4 * j + 3 + 1 + s' ≤ 4 * j + 3 + 1 + s' + (4 * j + 3 + 1 + s') := by omega
  have le' : k ≤ Q := by omega
  obtain ⟨γ'', tangent, product⟩ := exists_clutched_total ιe ιr i hi D G g cmap gin gout rank
    kpos kle mle c hc hcn
  obtain ⟨γ', same, normal⟩ := @exists_normal_gauss (4 * j + 3 + 1) s' Q k M.carrier M.topology M.charts f rank kpos γ''
    tangent kle le' c hc hcn
  have projection : ∀ y : N.space, (γ' y).projection = T.normalProjection (T.embed y) := by
    intro y
    rw [T.normalProjection_eq (T.embed y) y (T.retraction_embed y).symm]
    refine normal (show M from y) _ fun v => ?_
    have ran : ∀ w : Fin Q → ℝ,
        w ∈ LinearMap.range (fderiv ℝ T.retraction (T.embed y)).toLinearMap ↔
          w ∈ @derivativeRange Q M.carrier M.topology (4 * j + 3 + 1) M.charts f y := by
      intro w
      rw [frange]
    constructor
    · rintro ⟨a, rfl⟩
      exact (ran _).mp ⟨_, rfl⟩
    · intro hv
      obtain ⟨b, hb⟩ := (ran _).mpr hv
      exact ⟨WithLp.toLp 2 b, congrArg (WithLp.toLp 2) hb⟩
  set h : C(M, OrientedPlane (4 * j + 3 + 1 + s' + (4 * j + 3 + 1 + s'))
    (4 * j + 3 + 1 + s')) := g.comp cmap with hh
  have lowg : ∀ a < j, planeClass c (Nat.le_add_left (4 * j + 3 + 1 + s')
      (4 * j + 3 + 1 + s')) g a = 0 := by
    intro a ha
    have : Subsingleton (rationalHomology (TopCat.of (OnePoint (Fin (4 * j + 3 + 1) → ℝ)))
        (4 * (a + 1))) :=
      subsingleton_rationalHomology_sphere _ _ (by omega) (by omega)
    refine LinearMap.ext fun w => ?_
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  have pull : ∀ a, planeClass c mle h a =
      rationalCohomologyMap (TopCat.ofHom cmap) (4 * (a + 1))
        (planeClass c (Nat.le_add_left (4 * j + 3 + 1 + s')
          (4 * j + 3 + 1 + s')) g a) := fun a =>
    cohomologyMap_comp (TopCat.ofHom cmap) (TopCat.ofHom g) _ _
  have low : ∀ a < j, PowerSeries.coeff (a + 1) (total c mle h) = 0 := by
    intro a ha
    rw [coeff_total_eq_zero_iff, pull, lowg a ha, map_zero]
  have injective : Injective (rationalCohomologyMap (TopCat.ofHom cmap) (4 * (j + 1))) := by
    have a := injective_cohomology_of_collapse (m := 4 * j + 2) N cmap jj jopen cj only
    exact a
  have top : planeClass c mle h j ≠ 0 := by
    rw [pull]
    intro zero
    exact hne c hc hcn (injective (zero.trans (map_zero _).symm))
  have coeffs : ∀ a ≤ j, PowerSeries.coeff (a + 1) (total c kle γ'') +
      PowerSeries.coeff (a + 1) (total c mle h) = 0 := by
    intro a ha
    have e' := congrArg (PowerSeries.coeff (a + 1)) product
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero a),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at e'
    have rest : ∑ b ∈ Finset.range (a + 1), PowerSeries.coeff b (total c kle γ'') *
        PowerSeries.coeff (a + 1 - b) (total c mle h) =
        PowerSeries.coeff (a + 1) (total c mle h) := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, coeff_total_zero, one_mul,
        Nat.sub_zero]
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have e'' : a + 1 - (b + 1) = (a - (b + 1)) + 1 := by omega
      rw [e'', low _ (by omega), mul_zero]
    rw [rest, Nat.sub_self, coeff_total_zero, mul_one] at e'
    exact (add_comm _ _).trans e'
  set p : ∀ a : Fin (j + 1), rationalCohomology N.space (4 * (a.val + 1)) :=
    fun a => planeClass c le' γ' a.val with hp
  have plow : ∀ a : Fin (j + 1), a.val < j → p a = 0 := by
    intro a ha
    change planeClass c le' γ' a.val = 0
    rw [← coeff_total_eq_zero_iff, ← same]
    have h := coeffs a.val ha.le
    rwa [low a.val ha, add_zero] at h
  have ptop : p (Fin.last j) ≠ 0 := by
    change planeClass c le' γ' j ≠ 0
    intro zero
    rw [← coeff_total_eq_zero_iff, ← same] at zero
    have e' := coeffs j le_rfl
    rw [zero, zero_add, coeff_total_eq_zero_iff] at e'
    exact top e'
  have hq : Q = k + (4 * j + 3 + 1) := rfl
  have sig : ordinarySignature (show ClosedOrientedManifold.{0} (4 * (j + 1)) from N) ≠ 0 := by
    have pont : ∀ a : Fin (j + 1), IsSmoothRationalPontryagin N a.val (p a) := by
      intro a
      have h := isSmoothRationalPontryagin_gaussMap N T γ' projection hq a.val (hc a.val)
        (hcn a.val)
      rw [planeTangentClass_eq_planeClass c hq] at h
      exact h
    refine ordinarySignature_ne_zero_of_pontryagin j
      (show ClosedOrientedManifold.{0} (4 * (j + 1)) from N) manifold p pont plow
      fun zero => ptop ?_
    exact eq_zero_of_apply_rationalFundamentalClass
      (show ClosedOrientedManifold.{0} (4 * (j + 1)) from N) (p (Fin.last j)) zero
  refine ⟨show ClosedOrientedManifold.{0} (4 * (j + 1)) from N, M, Homeomorph.refl _, d,
    Mconnected, ?_, ?_, sig⟩
  · exact ⟨(Homeomorph.setCongr ιr.symm : ((d.toFun '' ball 0 1)ᶜ : Set M) ≃ₜ range ι).trans
      ιe.toHomeomorph.symm⟩
  · have : Nonempty S.toCompactManifold := by
      have h := S.pathConnectedSpace hn1
      exact h.nonempty
    exact isParallelizable_exterior (S := S.toCompactManifold) (by omega) G ιe ιr fsmooth fi
      (d.boundaryParametrization (S := S.toCompactManifold) e)

end Novikov.HomotopySphere.EvenSurgery.Closing
