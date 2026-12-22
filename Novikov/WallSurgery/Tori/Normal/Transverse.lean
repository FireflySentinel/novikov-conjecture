module

public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.Normal.Faces
public import Novikov.WallSurgery.Tori.Normal.Frame

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n}

def twistFrame (γ : Twist k K) (x : EuclideanSpace ℝ (Fin k)) : (Fin K → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).toContinuousLinearMap.comp
    (twistOp γ x)).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).symm.toContinuousLinearMap

theorem bijective_twistFrame (γ : Twist k K) (x : EuclideanSpace ℝ (Fin k)) :
    Bijective (twistFrame γ x) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).bijective.comp
    ((ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_twistOp γ x)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).symm.bijective)

def bandRegion (k n : ℕ) : Set (Target (k + 1) n) :=
  {z | 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ∧
    |(z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤
      sin (π / 8) * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖}

theorem isClosed_bandRegion (k n : ℕ) : IsClosed (bandRegion k n) := by
  have h : Continuous fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp continuous_fst
  exact (isClosed_le continuous_const h.norm).inter
    (isClosed_le ((PiLp.continuous_apply 2 _ (Fin.last k)).comp h).abs
      (continuous_const.mul h.norm))

theorem initCoords_ne_zero_of_mem_bandRegion {z : Target (k + 1) n} (hz : z ∈ bandRegion k n) :
    initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := by
  intro h
  have h₁ := norm_sq_eq_init_add_last (z.1 : EuclideanSpace ℝ (Fin (k + 1)))
  rw [h, norm_zero, zero_pow two_ne_zero, zero_add] at h₁
  have h₂ := hz.1
  have h₃ := hz.2
  have h₄ : sin (π / 8) < 1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl (by linarith [pi_pos])
  have h₅ : |(z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| =
      ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    rw [← abs_norm (z.1 : EuclideanSpace ℝ (Fin (k + 1)))]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h₁.symm
  rw [h₅] at h₃
  nlinarith

theorem exists_twistTriv (γ : Twist k K) {y : StructureRep k n} (e : TwistedEmbedding K γ y) :
    ∃ τ : C(Target (k + 1) n, (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)),
      ∀ z ∈ bandRegion k n, τ z = twistFrame γ (initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) := by
  have hc : ContinuousOn (fun z : Target (k + 1) n =>
      twistFrame γ (initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1))))) (bandRegion k n) := by
    have h₁ : ContinuousOn (fun z : Target (k + 1) n =>
        twistOp γ (initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1))))) (bandRegion k n) :=
      e.contDiffOn_twistOp.continuousOn.comp
        (initCoords.continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
        fun z hz => initCoords_ne_zero_of_mem_bandRegion hz
    exact (continuousOn_const.clm_comp h₁).clm_comp continuousOn_const
  let g : C(bandRegion k n, (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)) :=
    ⟨fun z => twistFrame γ (initCoords (z.1.1 : EuclideanSpace ℝ (Fin (k + 1)))),
      continuousOn_iff_continuous_domRestrict.1 hc⟩
  obtain ⟨τ, hτ⟩ := g.exists_restrict_eq (isClosed_bandRegion k n)
  exact ⟨τ, fun z hz => DFunLike.congr_fun hτ ⟨z, hz⟩⟩

def twistCoefficient (τ : C(Target (k + 1) n, (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)))
    (γ : Twist k K)
    (hτ : ∀ z ∈ bandRegion k n,
      τ z = twistFrame γ (initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1))))) :
    Coefficient (k + 1) n (equatorBand k) where
  bundle :=
    { amb := K
      rank := K
      proj := ContinuousMap.const _ (ContinuousLinearMap.id ℝ (Fin K → ℝ))
      idem := fun _ => rfl
      finrank_range := fun _ => by
        change Module.finrank ℝ (LinearMap.range (LinearMap.id : (Fin K → ℝ) →ₗ[ℝ] _)) = K
        rw [LinearMap.range_id, finrank_top, Module.finrank_fin_fun] }
  triv := τ
  triv_proj _ _ := rfl
  bijOn_triv z hz := by
    obtain ⟨u, hu, r, hr, h⟩ := hz
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr.1
    have hn : ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = r := by
      rw [h, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hr0]
    have hz' : z ∈ bandRegion k n := by
      refine ⟨hn ▸ hr.1, ?_⟩
      rw [hn, h]
      change |r * (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤ _
      rw [abs_mul, abs_of_nonneg hr0, mul_comm (sin (π / 8))]
      exact mul_le_mul_of_nonneg_left (le_of_lt hu) hr0
    have e₁ : {w : Fin K → ℝ | ContinuousLinearMap.id ℝ (Fin K → ℝ) w = w} = univ :=
      eq_univ_of_forall fun _ => rfl
    change BijOn (τ z) {w | ContinuousLinearMap.id ℝ (Fin K → ℝ) w = w} univ
    rw [e₁, hτ z hz']
    exact bijOn_univ.2 (bijective_twistFrame γ _)

theorem nonempty_cobordism_of_data {D : ℕ} (hD : D = k + 1 + n)
    (ξ : Coefficient (k + 1) n (equatorBand k)) (W : CompactManifold.{0} (manifoldModel D))
    (f : C(W, Target (k + 1) n))
    (hn : ∀ x ∈ (manifoldModel D).boundary W,
      ‖((f x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1)
    (c : collarDomain (k + 1) n (equatorBand k) → W)
    (hc₁ : IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel D) ∞ c)
    (hc₂ : ∀ a b, c a = c b ↔
      a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2)
    (hc₃ : ∀ a, f (c a) = collarPoint a.1)
    (hc₄ : range c = f ⁻¹' collarImage (k + 1) n (equatorBand k))
    (F : StableFraming (manifoldModel D) (ξ.bundle.pullback f) 0)
    (hF : ∀ a : collarDomain (k + 1) n (equatorBand k), (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      F.toFun (c a) (mfderiv (collarModel (k + 1) n) (manifoldModel D) c a v, w, u) =
        (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
            𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v) ∘ Fin.cast hD,
          ξ.triv (f (c a)) w, u))
    (i : y.manifold → W)
    (hi : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel D) ∞ i)
    (hir : range i = {p | p ∈ (manifoldModel D).boundary W ∧ f p ∈ lowerTarget k n})
    (hif : ∀ q, ((f (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧ (f (i q)).2 = (y.map q).2)
    (j : y'.manifold → W)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel D) ∞ j)
    (hjr : range j = {p | p ∈ (manifoldModel D).boundary W ∧ f p ∈ upperTarget k n})
    (hjf : ∀ q, ((f (j q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧ (f (j q)).2 = (y'.map q).2) :
    Nonempty (Cobordism y y') := by
  subst hD
  exact ⟨⟨⟨ξ, ⟨W, f, hn, ⟨c, hc₁, hc₂, hc₃, hc₄⟩, 0, F, fun a ha v w u => hF a ha v w u⟩⟩,
    ⟨i, hi, hir, hif⟩, ⟨j, hj, hjr, hjf⟩⟩⟩

theorem TwistedEmbedding.nonempty_cobordism (e : TwistedEmbedding K γ y)
    (e' : TwistedEmbedding K γ y') (h : e.collapse.Homotopic e'.collapse) :
    Nonempty (Cobordism y y') := by
  obtain ⟨H⟩ := h
  obtain ⟨Φ⟩ := nonempty_levelFunction H
  obtain ⟨τ, hτ⟩ := exists_twistTriv γ e
  set ξ := twistCoefficient τ γ hτ with hξ
  have hl : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall (-1) v.1 →
        levelValue H p = e.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) :=
    fun r hr v p => levelValue_lower H hr v p
  have hu : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall 1 v.1 →
        levelValue H p = e'.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) :=
    fun r hr v p => levelValue_upper H hr v p
  have hl' : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall (-(1 : ℝ)) v.1 →
        levelValue H p = e.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) :=
    hl
  have hu' : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall (-(-1 : ℝ)) v.1 →
        levelValue H p = e'.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) := by
    rw [neg_neg]
    exact hu
  have hbnd : ∀ x : Φ.Total, ‖(Φ.point x).2.1‖ = 1 → 1 / 2 ≤ ‖(Φ.point x).2.1‖ :=
    fun x hx => by
      rw [hx]
      norm_num
  let F : StableFraming (manifoldModel (k + n + 1)) (ξ.bundle.pullback Φ.totalMap) 0 :=
    { toFun := Φ.frameMap
      continuous := Φ.continuous_frameMap
      apply_proj := fun _ _ _ _ => rfl
      bijOn := fun x => by
        have e₁ : {p : TangentSpace (manifoldModel (k + n + 1)) x × (Fin K → ℝ) × (Fin 0 → ℝ) |
            (ξ.bundle.pullback Φ.totalMap).proj x p.2.1 = p.2.1} = univ :=
          eq_univ_of_forall fun _ => rfl
        change BijOn (Φ.frameMap x) _ univ
        exact e₁ ▸ bijOn_univ.2 (Φ.bijective_frameMap x) }
  have htl : ∀ q, ((Φ.totalMap (Φ.faceIncl e neg_one_sq hl q)).1 :
        EuclideanSpace ℝ (Fin (k + 1))) =
        hemiBall (-1) ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
      (Φ.totalMap (Φ.faceIncl e neg_one_sq hl q)).2 = (y.map q).2 := by
    intro q
    obtain ⟨h₁, h₂⟩ := Φ.totalMap_lower (Φ.faceIncl_mem_faceSet e neg_one_sq hl q)
    rw [Φ.faceData_faceIncl e neg_one_sq hl] at h₁ h₂
    refine ⟨?_, h₂⟩
    rw [h₁, Φ.point_faceIncl, LevelFunction.norm_faceSource e neg_one_sq, one_smul]
  have htu : ∀ q, ((Φ.totalMap (Φ.faceIncl e' (one_pow 2) hu q)).1 :
        EuclideanSpace ℝ (Fin (k + 1))) =
        hemiBall 1 ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
      (Φ.totalMap (Φ.faceIncl e' (one_pow 2) hu q)).2 = (y'.map q).2 := by
    intro q
    obtain ⟨h₁, h₂⟩ := Φ.totalMap_upper (Φ.faceIncl_mem_faceSet e' (one_pow 2) hu q)
    rw [Φ.faceData_faceIncl e' (one_pow 2) hu] at h₁ h₂
    refine ⟨?_, h₂⟩
    rw [h₁, Φ.point_faceIncl, LevelFunction.norm_faceSource e' (one_pow 2), one_smul]
  have hrl : range (Φ.faceIncl e neg_one_sq hl) =
      {p | p ∈ (manifoldModel (k + n + 1)).boundary Φ.Total ∧ Φ.totalMap p ∈ lowerTarget k n} := by
    rw [Φ.range_faceIncl e e' neg_one_sq (by rw [neg_neg, one_pow]) hl hu'
      (fun x hx => ?_) fun q => (htl q).1]
    · ext x
      refine and_congr_right fun hx => ?_
      have h₁ := Φ.norm_totalMap ((Φ.mem_boundary_iff x).1 hx)
      rw [neg_one_mul, neg_nonneg]
      exact ⟨fun h => ⟨h₁, h⟩, fun h => h.2⟩
    rcases Φ.mem_faceSet_or (hbnd x hx) with h | h
    · exact Or.inl h
    have h' : x ∈ Φ.faceSet (-(-1 : ℝ)) := by rwa [neg_neg]
    refine Or.inr ⟨h', ?_⟩
    have h₁ := (Φ.totalMap_upper h).1
    rw [hx, one_smul] at h₁
    rw [neg_neg]
    exact h₁
  have hru : range (Φ.faceIncl e' (one_pow 2) hu) =
      {p | p ∈ (manifoldModel (k + n + 1)).boundary Φ.Total ∧ Φ.totalMap p ∈ upperTarget k n} := by
    rw [Φ.range_faceIncl e' e (one_pow 2) neg_one_sq hu hl (fun x hx => ?_) fun q => (htu q).1]
    · ext x
      refine and_congr_right fun hx => ?_
      have h₁ := Φ.norm_totalMap ((Φ.mem_boundary_iff x).1 hx)
      rw [one_mul]
      exact ⟨fun h => ⟨h₁, h⟩, fun h => h.2⟩
    rcases Φ.mem_faceSet_or (hbnd x hx) with h | h
    · have h₁ := (Φ.totalMap_lower h).1
      rw [hx, one_smul] at h₁
      exact Or.inr ⟨h, h₁⟩
    · exact Or.inl h
  have hcast : k + n + 1 = k + 1 + n := by omega
  refine nonempty_cobordism_of_data hcast ξ Φ.levelSet.toCompactManifold Φ.totalMap
    (fun x hx => Φ.norm_totalMap ((Φ.mem_boundary_iff x).1 hx)) Φ.collarMap
    Φ.isLocalDiffeomorph_collarMap Φ.collarMap_eq_iff Φ.totalMap_collarMap Φ.range_collarMap F
    (fun a ha v w u => ?_) (Φ.faceIncl e neg_one_sq hl)
    (Φ.isSmoothEmbedding_faceIncl e neg_one_sq hl) hrl
    (fun q => ⟨(htl q).1.trans (reflectedHemisphere_eq_hemiBall _).symm, (htl q).2⟩)
    (Φ.faceIncl e' (one_pow 2) hu) (Φ.isSmoothEmbedding_faceIncl e' (one_pow 2) hu) hru
    fun q => ⟨(htu q).1.trans (hemisphere_eq_hemiBall _).symm, (htu q).2⟩
  have hmem : (collarPoint a.1 : Target (k + 1) n) ∈ bandRegion k n := by
    have h₁ : ‖((collarPoint a.1 : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ =
        1 - (a.1.2.2 : ℝ) / 2 := norm_collarSource (K := K) a
    have h0 : 0 ≤ 1 - (a.1.2.2 : ℝ) / 2 := le_trans (by norm_num) (collarRadius a).1.le
    refine ⟨by rw [h₁]; linarith, ?_⟩
    rw [h₁]
    change |(1 - (a.1.2.2 : ℝ) / 2) * (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤ _
    rw [abs_mul, abs_of_nonneg h0, mul_comm (sin (π / 8))]
    exact mul_le_mul_of_nonneg_left (le_of_lt a.2.1) h0
  have hv : Φ.frameVector (Φ.collarMap a)
      (mfderiv (collarModel (k + 1) n) (manifoldModel (k + n + 1)) Φ.collarMap a v) w =
      angleCoords (collarSource (K := K) a)
          (mfderiv (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n)
            (collarSource (K := K) (k := k) (n := n)) a v) +
        (0, 0, twistOp γ (initCoords ((collarPoint a.1 : Target (k + 1) n).1 :
          EuclideanSpace ℝ (Fin (k + 1)))) (WithLp.toLp 2 w)) := by
    change angleCoords (Φ.point (Φ.collarMap a)) (Φ.pointDeriv (Φ.collarMap a)
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + n + 1)) Φ.collarMap a v)) +
      Φ.normalLift (Φ.collarMap a) (WithLp.toLp 2 w) = _
    exact congrArg₂ (· + ·) (congrArg₂ (fun p t => angleCoords p t) (Φ.point_collarMap a)
      (Φ.mfderiv_collarMap a v)) (Φ.normalLift_collarMap a ha _)
  have hw : LevelFunction.frameCoords K k n (0, 0, twistOp γ (initCoords ((collarPoint a.1 :
      Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))) (WithLp.toLp 2 w)) =
      (0, ξ.triv (Φ.totalMap (Φ.collarMap a)) w) := by
    rw [Φ.totalMap_collarMap]
    change _ = (0, τ (collarPoint a.1) w)
    rw [hτ _ hmem]
    refine Prod.ext ?_ rfl
    funext j
    change appendStab (k + 1) n (0, 0) _ = 0
    rw [Prod.mk_zero_zero, map_zero]
    rfl
  have key : LevelFunction.frameCoords K k n (Φ.frameVector (Φ.collarMap a)
      (mfderiv (collarModel (k + 1) n) (manifoldModel (k + n + 1)) Φ.collarMap a v) w) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v) ∘ Fin.cast hcast,
        ξ.triv (Φ.totalMap (Φ.collarMap a)) w) := by
    rw [hv, map_add, LevelFunction.angleCoords_mfderiv_collarSource a v, hw]
    exact Prod.ext (add_zero _) (zero_add _)
  exact (Φ.frameMap_apply _ _ _ _).trans
    (Prod.ext (Prod.ext_iff.1 key).1 (Prod.ext (Prod.ext_iff.1 key).2 rfl))

end Novikov.WallSurgery.Tori
