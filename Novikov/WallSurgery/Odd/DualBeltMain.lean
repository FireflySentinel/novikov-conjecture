module

public import Novikov.WallSurgery.Odd.DualBeltProof

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism SurgeryTube Surgery openUnitBall)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (FramingExtendsIn)

universe u v

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k : ℕ}
  {P Q : NormalMap.{u} ξ (2 * k + 1)} {B : CompactManifold.{u} (closedModel (2 * k))}
  {c : RelativeCobordism P.manifold Q.manifold B}
  {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
  (τ : SurgeryTrace T s c) (G : NormalBordism P Q c) {a : ℝ} (ha : 0 < a)
  (R : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem belt_det_neg {s l e : ℝ} (s0 : 0 ≤ s) (h : l * e < 0) :
    (1 - s) ^ 2 * (l * e) - s ^ 2 < 0 := by
  rcases s0.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using h
  · have : (1 - s) ^ 2 * (l * e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.le
    linarith [pow_pos h0 2]

theorem belt_two_by_two {s l e r m : ℝ} (s0 : 0 ≤ s) (h : l * e < 0)
    (h1 : (1 - s) * l * r + s * m = 0) (h2 : s * r + (1 - s) * e * m = 0) : r = 0 ∧ m = 0 := by
  have d := (belt_det_neg s0 h).ne
  have hr : r * ((1 - s) ^ 2 * (l * e) - s ^ 2) = 0 := by
    linear_combination ((1 - s) * e) * h1 - s * h2
  have hm : m * ((1 - s) ^ 2 * (l * e) - s ^ 2) = 0 := by
    linear_combination ((1 - s) * l) * h2 - s * h1
  exact ⟨(mul_eq_zero.1 hr).resolve_right d, (mul_eq_zero.1 hm).resolve_right d⟩

theorem belt_solve {s l e m o : ℝ} (s0 : 0 ≤ s) (h : l * e < 0) :
    ∃ r t : ℝ, (1 - s) * l * r + s * t = m ∧ s * r + (1 - s) * e * t = o := by
  have d := (belt_det_neg s0 h).ne
  set D := (1 - s) ^ 2 * (l * e) - s ^ 2 with hD
  refine ⟨((1 - s) * e * m - s * o) / D, ((1 - s) * l * o - s * m) / D, ?_, ?_⟩
  · field_simp
    rw [hD]
    ring
  · field_simp
    rw [hD]
    ring

theorem bijective_polarDeriv_radial
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
    {f : HandleSphere (k + 1) × V → M}
    (hf : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ f)
    (z : HandleSphere (k + 1)) :
    Bijective (fun q : V × V =>
      (polarDeriv (manifoldModel (2 * k + 1)) f z q, ⟪(z : V), q.1⟫)) := by
  have b : Bijective (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × V) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) from mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f
        (z, 0)) := ((hf (z, 0)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have e : ∀ x y : V, polarDeriv (manifoldModel (2 * k + 1)) f z (x, y) =
      (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × V) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
        mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f (z, 0))
          (sphereDeriv z x, y) := fun x y => polarDeriv_apply hf.contMDiff z x y
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change polarDeriv (manifoldModel (2 * k + 1)) f z (x, y) =
      polarDeriv (manifoldModel (2 * k + 1)) f z (x', y') at h1
    change ⟪(z : V), x⟫ = ⟪(z : V), x'⟫ at h2
    rw [e, e] at h1
    obtain ⟨d, hy⟩ := Prod.ext_iff.1 (b.injective h1)
    change sphereDeriv z x = sphereDeriv z x' at d
    change y = y' at hy
    refine Prod.ext ?_ hy
    change x = x'
    rw [← sphereIncl_sphereDeriv z x, ← sphereIncl_sphereDeriv z x', d, h2]
  · rintro ⟨u, r⟩
    obtain ⟨⟨v, y⟩, h⟩ := b.surjective u
    refine ⟨(sphereIncl z v + r • z.1, y), Prod.ext ?_ (inner_sphereIncl z v r)⟩
    change polarDeriv (manifoldModel (2 * k + 1)) f z (sphereIncl z v + r • z.1, y) = u
    rw [e, sphereDeriv_sphereIncl]
    exact h

include τ G ha in
theorem exists_framingExtends_belt_trace (hk : 2 ≤ k) :
    ∃ β : SphereDatum Q.map (k + 1), (∀ x, β.sphere x = beltTube (s := s) ha R (x, 0)) ∧
      FramingExtendsIn Q.framing (beltTube (s := s) ha R) β.disc := by
  obtain ⟨Fu, hFu, hQF⟩ := G.restrict_upper
  set f := beltTube (s := s) ha R with hfd
  have hfl : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ f :=
    isLocalDiffeomorph_beltTube ha R
  have hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ f := hfl.contMDiff
  have hfb : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f p) :=
    fun p => ((hfl p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hf0 : Continuous fun z : HandleSphere (k + 1) => f (z, 0) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have Rn : ∀ y : V, ‖y‖ ≤ 1 → ‖R y‖ ≤ 1 := fun y h => by rwa [R.norm_map]
  have Rs : ∀ z : HandleSphere (k + 1), ‖R z.1‖ ≤ 1 := fun z =>
    Rn _ (mem_sphere_zero_iff_norm.1 z.2).le
  have base : ∀ z : HandleSphere (k + 1), cocoreMap τ.handle (0, R z.1) = c.upper (f (z, 0)) := by
    intro z
    have h := upper_new_point τ (sphereIsometry k R z)
    refine h.trans (congrArg (fun p => c.upper (s.new p)) (beltMap_zero ha R z).symm)
  have hn : 2 * k + 1 = 2 * k + 1 := rfl
  set bsp := boundarySplit (2 * k + 1) ξ.rank G.stab with hbsp
  set GF : c.total → (((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
      (Fin G.stab → ℝ)) →L[ℝ] ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
        (Fin ξ.rank → ℝ) × (Fin G.stab → ℝ) := fun p => G.framing.toFun p with hGF
  set FF : Q.manifold → ((Fin (2 * k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ)) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ) :=
    fun p => Fu.toFun p with hFF
  have Gp : ∀ (p : c.total) v w d, GF p (v, ξ.proj (G.map p) w, d) = GF p (v, w, d) :=
    fun p v w d => G.framing.apply_proj p v w d
  have Gb : ∀ p : c.total, BijOn (GF p) {q | ξ.proj (G.map p) q.2.1 = q.2.1} univ :=
    fun p => G.framing.bijOn p
  have Fp : ∀ (p : Q.manifold) v w d, FF p (v, ξ.proj (Q.map p) w, d) = FF p (v, w, d) :=
    fun p v w d => Fu.apply_proj p v w d
  have Fb : ∀ p : Q.manifold, BijOn (FF p) {q | ξ.proj (Q.map p) q.2.1 = q.2.1} univ :=
    fun p => Fu.bijOn p
  set ν : (p : Q.manifold) → (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun p => -G.inward' p with hν
  set du : (p : Q.manifold) → (Fin (2 * k + 1) → ℝ) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun p => mfderiv (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) c.upper p with hdu
  have hF : ∀ p v w (d : Fin (G.stab + 1) → ℝ), FF p (v, w, d) =
      bsp (GF (c.upper p) (du p v + d (Fin.last G.stab) • ν p, w, fun i => d i.castSucc)) :=
    fun p v w d => hFu p v w d
  have Gbase : ∀ (p q : c.total), p = q → ∀ v w d, GF p (v, w, d) = GF q (v, w, d) :=
    fun p q h v w d => framing_congr_point G h v w d
  set Df : HandleSphere (k + 1) → (V × V) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
    fun z => polarDeriv (manifoldModel (2 * k + 1)) f z with hDf
  set N : HandleSphere (k + 1) → (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun z => cocoreDer τ.handle (R z.1) (0, R z.1) with hN
  set B0 := beltDeriv k a with hB0
  set A : V → (V × V) →L[ℝ] (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun y =>
    (cocoreDer τ.handle (R y)).comp ((B0.comp (ContinuousLinearMap.snd ℝ V V)).prod
      ((R.toContinuousLinearEquiv : V →L[ℝ] V).comp (ContinuousLinearMap.fst ℝ V V))) with hA
  have Ab : ∀ y : V, ‖y‖ ≤ 1 → Bijective (A y) := fun y hy => by
    have i := bijective_cocoreDer τ.handle hn (Rn y hy)
    have j : Bijective (fun q : V × V => (B0 q.2, R q.1)) := by
      have b0 : Bijective B0 := bijective_beltDeriv (k := k) ha
      refine ⟨fun p q h => ?_, fun t => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext (R.injective h2) (b0.injective h1)
      · obtain ⟨e, he⟩ := b0.surjective t.1
        exact ⟨(R.symm t.2, e), Prod.ext he (R.apply_symm_apply _)⟩
    exact i.comp j
  have polar : ∀ (z : HandleSphere (k + 1)) (q : V × V),
      A z.1 q = du (f (z, 0)) (Df z q) + ⟪(z : V), q.1⟫ • N z := fun z q =>
    cocoreDer_polar τ ha R z q.1 q.2
  set O : HandleSphere (k + 1) → (Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) ×
      (Fin (G.stab + 1) → ℝ) :=
    fun z => bsp (GF (cocoreMap τ.handle (0, R z.1)) (N z, 0, 0)) with hO
  have Oc : Continuous O := by
    have t := continuous_cocoreDer τ.handle (y := fun z : HandleSphere (k + 1) => R z.1)
      (v := fun z : HandleSphere (k + 1) => ((0 : V), R z.1))
      (R.continuous.comp continuous_subtype_val)
      (continuous_const.prodMk (R.continuous.comp continuous_subtype_val)) Rs
    exact bsp.continuous.comp (G.framing.continuous.comp (t.prodMk
      (continuous_const (y := ((0 : Fin ξ.amb → ℝ), (0 : Fin G.stab → ℝ))))))
  set K : HandleSphere (k + 1) → ((V × V) × (Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ)) →L[ℝ]
      ((Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ)) × ℝ := fun z =>
    ((FF (f (z, 0))).comp (((Df z).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _))).prod
      ((innerSL ℝ (z : V)).comp ((ContinuousLinearMap.fst ℝ V V).comp
        (ContinuousLinearMap.fst ℝ _ _))) with hK
  have FDc : ∀ q : V × V, Continuous fun z : HandleSphere (k + 1) =>
      (⟨f (z, 0), Df z q⟩ : TangentBundle (manifoldModel (2 * k + 1)) Q.manifold) :=
    fun q => continuous_polarDeriv hf q
  have Kc : Continuous K := by
    refine continuous_clm_apply.2 fun q => ?_
    refine Continuous.prodMk ?_ ?_
    · exact Fu.continuous.comp ((FDc q.1).prodMk (continuous_const (y := q.2)))
    · exact continuous_subtype_val.inner (𝕜 := ℝ) continuous_const
  have Kb : ∀ z : HandleSphere (k + 1),
      BijOn (K z) {q | ξ.proj (Q.map (f (z, 0))) q.2.1 = q.2.1} univ := by
    intro z
    have P := bijective_polarDeriv_radial hfl z
    refine ⟨fun _ _ => mem_univ _, fun p hp q hq h => ?_, fun t _ => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have j := (Fb (f (z, 0))).injOn (x₁ := (Df z p.1, p.2.1, p.2.2)) hp
        (x₂ := (Df z q.1, q.2.1, q.2.2)) hq h1
      obtain ⟨j1, j2⟩ := Prod.ext_iff.1 j
      exact Prod.ext (P.injective (Prod.ext j1 h2)) j2
    · obtain ⟨y, hy, e⟩ := (Fb (f (z, 0))).surjOn (mem_univ t.1)
      obtain ⟨x, hx⟩ := P.surjective (y.1, t.2)
      obtain ⟨x1, x2⟩ := Prod.ext_iff.1 hx
      refine ⟨(x, y.2), hy, Prod.ext ?_ x2⟩
      change FF (f (z, 0)) (Df z x, y.2) = t.1
      rw [show Df z x = y.1 from x1]
      exact e
  obtain ⟨Ki, Kic, _, Kib, KiK⟩ := Tori.exists_fibrewise_inverse
    (fun z => (ContinuousLinearMap.id ℝ (V × V)).prodMap
      ((ξ.proj (Q.map (f (z, 0)))).prodMap (ContinuousLinearMap.id ℝ (Fin (G.stab + 1) → ℝ))))
    (fun _ => ContinuousLinearMap.id ℝ _) K
    (((ContinuousLinearMap.prodMapL ℝ (V × V) (V × V)
        ((Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ))
        ((Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ))).continuous).comp
      (continuous_const.prodMk (((ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ)
        (Fin ξ.amb → ℝ) (Fin (G.stab + 1) → ℝ) (Fin (G.stab + 1) → ℝ)).continuous).comp
          ((ξ.proj.continuous.comp (Q.map.continuous.comp hf0)).prodMk continuous_const))))
    continuous_const Kc (fun _ _ => rfl) (fun z => by
      have e : {v : (V × V) × (Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ) |
          (ContinuousLinearMap.id ℝ (V × V)).prodMap ((ξ.proj (Q.map (f (z, 0)))).prodMap
            (ContinuousLinearMap.id ℝ (Fin (G.stab + 1) → ℝ))) v = v} =
          {q | ξ.proj (Q.map (f (z, 0))) q.2.1 = q.2.1} :=
        Set.ext fun v => ⟨fun h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1,
          fun h => Prod.ext rfl (Prod.ext h rfl)⟩
      have e' : {w : ((Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (G.stab + 1) → ℝ)) × ℝ |
          ContinuousLinearMap.id ℝ _ w = w} = univ := Set.ext fun _ => iff_of_true rfl trivial
      rw [e, e']
      exact Kb z)
  set kpre : HandleSphere (k + 1) → (V × V) × (Fin ξ.amb → ℝ) × (Fin (G.stab + 1) → ℝ) :=
    fun z => Ki z (O z, 0) with hpre
  have prec : Continuous kpre := Kic.clm_apply (Oc.prodMk continuous_const)
  set lam : HandleSphere (k + 1) → ℝ := fun z => (kpre z).2.2 (Fin.last G.stab) with hlam
  have lamc : Continuous lam :=
    (continuous_apply (Fin.last G.stab)).comp (continuous_snd.comp (continuous_snd.comp prec))
  have pres : ∀ z, FF (f (z, 0)) (Df z (kpre z).1, 0,
        Pi.single (Fin.last G.stab) (lam z)) = O z ∧ ⟪(z : V), (kpre z).1.1⟫ = 0 ∧
      du (f (z, 0)) (Df z (kpre z).1) + lam z • ν (f (z, 0)) = N z := by
    intro z
    have h := KiK z (O z, 0)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change FF (f (z, 0)) (Df z (kpre z).1, (kpre z).2) = O z at h1
    change ⟪(z : V), (kpre z).1.1⟫ = 0 at h2
    have fib : ξ.proj (Q.map (f (z, 0))) (kpre z).2.1 = (kpre z).2.1 := by
      have m := (Kib z).mapsTo (x := (O z, 0)) (show (ContinuousLinearMap.id ℝ _) (O z, (0 : ℝ)) =
        (O z, (0 : ℝ)) from rfl)
      exact congrArg (fun p => p.2.1) m
    have g := (hF (f (z, 0)) (Df z (kpre z).1) (kpre z).2.1 (kpre z).2.2).symm.trans h1
    have g' := bsp.injective (g.trans (congrArg bsp
      (Gbase _ _ (base z) (N z) 0 0)))
    have fib' : ξ.proj (G.map (c.upper (f (z, 0)))) (kpre z).2.1 = (kpre z).2.1 := by
      rw [G.map_upper]
      exact fib
    have j := (Gb (c.upper (f (z, 0)))).injOn
      (x₁ := (du (f (z, 0)) (Df z (kpre z).1) + (kpre z).2.2 (Fin.last G.stab) • ν (f (z, 0)),
        (kpre z).2.1, fun i => (kpre z).2.2 i.castSucc)) fib'
      (x₂ := (N z, 0, 0)) (map_zero _) g'
    obtain ⟨j1, j2⟩ := Prod.ext_iff.1 j
    obtain ⟨j2, j3⟩ := Prod.ext_iff.1 j2
    have w0 : (kpre z).2.1 = 0 := j2
    have dz : (kpre z).2.2 = Pi.single (Fin.last G.stab) (lam z) := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [Pi.single_eq_same]
      | cast i =>
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
        exact congrFun j3 i
    refine ⟨?_, h2, j1⟩
    rw [← w0, ← dz]
    exact h1
  have lam0 : ∀ z, lam z ≠ 0 := by
    intro z h
    obtain ⟨_, h2, h3⟩ := pres z
    rw [h, zero_smul, add_zero] at h3
    have e1 := polar z (kpre z).1
    rw [h2, zero_smul, add_zero, h3] at e1
    have e2 : A z.1 ((z : V), 0) = N z := by
      change cocoreDer τ.handle (R z.1) (B0 0, R z.1) = cocoreDer τ.handle (R z.1) (0, R z.1)
      rw [map_zero]
    have i := (Ab z.1 (mem_sphere_zero_iff_norm.1 z.2).le).injective (e1.trans e2.symm)
    have q : (kpre z).1.1 = z.1 := congrArg Prod.fst i
    rw [q, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2] at h2
    norm_num at h2
  have : PreconnectedSpace (HandleSphere (k + 1)) := by
    refine Subtype.preconnectedSpace (isPreconnected_sphere ?_ _ _)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ (by omega : 0 < k)
  set z0 : HandleSphere (k + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩ with hz0
  set ε : ℝ := if 0 < lam z0 then -1 else 1 with hε
  have sign : ∀ z, lam z * ε < 0 := by
    have pos : ∀ x y : HandleSphere (k + 1), 0 < lam x → 0 < lam y := by
      intro x y h
      by_contra c'
      obtain ⟨t, ht⟩ := intermediate_value_univ y x lamc ⟨le_of_not_gt c', h.le⟩
      exact lam0 t ht
    intro z
    by_cases h : 0 < lam z0
    · rw [hε, ite_eq_left h]
      linarith [pos z0 z h]
    · rw [hε, ite_eq_right h, mul_one]
      exact lt_of_le_of_ne (le_of_not_gt fun c' => h (pos z z0 c')) (lam0 z)
  have ε0 : ε ≠ 0 := fun h => by
    have := sign z0
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  set c1 : (Fin (G.stab + 1 + 0) → ℝ) →L[ℝ] (Fin (G.stab + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 0 i) with hc1
  set cI : (Fin (G.stab + 1 + 0) → ℝ) →L[ℝ] (Fin G.stab → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 0 i.castSucc) with hcI
  set cL : (Fin (G.stab + 1 + 0) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (Fin.castAdd 0 (Fin.last G.stab)) with hcL
  set D := (V × V) × (Fin ξ.amb → ℝ) × (Fin (G.stab + 1 + 0) → ℝ) with hD
  set p1 : D →L[ℝ] V × V := ContinuousLinearMap.fst ℝ _ _ with hp1
  set pw : D →L[ℝ] (Fin ξ.amb → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hpw
  set pc : D →L[ℝ] (Fin (G.stab + 1 + 0) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hpc
  set Ψ0 : closedBall (0 : V) 1 → D →L[ℝ] ((Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) ×
      (Fin (G.stab + 1) → ℝ)) × ℝ × (Fin 0 → ℝ) := fun y =>
    ((bsp : _ →L[ℝ] _).comp ((GF (cocoreMap τ.handle (0, R y.1))).comp
      (((A y.1).comp p1).prod (pw.prod (cI.comp pc))))).prod
        ((ε • cL.comp pc).prod 0) with hΨ0
  set rad : HandleSphere (k + 1) → D →L[ℝ] ℝ := fun z =>
    (innerSL ℝ (z : V)).comp ((ContinuousLinearMap.fst ℝ V V).comp p1) with hrad
  set Ψ1 : I × HandleSphere (k + 1) → D →L[ℝ] ((Fin (2 * k + 1) → ℝ) × (Fin ξ.rank → ℝ) ×
      (Fin (G.stab + 1) → ℝ)) × ℝ × (Fin 0 → ℝ) := fun p =>
    (((FF (f (p.2, 0))).comp (((Df p.2).comp p1).prod (pw.prod (c1.comp pc -
        (1 - (p.1 : ℝ)) • (cL.comp pc).smulRight (Pi.single (Fin.last G.stab) 1))))) +
      (1 - (p.1 : ℝ)) • (rad p.2).smulRight (O p.2)).prod
        ((((1 - (p.1 : ℝ)) * ε) • cL.comp pc + (p.1 : ℝ) • rad p.2).prod 0) with hΨ1
  have Ψ0a : ∀ y (q : D), Ψ0 y q = (bsp (GF (cocoreMap τ.handle (0, R y.1))
      (A y.1 q.1, q.2.1, cI q.2.2)), ε * cL q.2.2, 0) := fun _ _ => rfl
  have Ψ1a : ∀ p (q : D), Ψ1 p q = (FF (f (p.2, 0)) (Df p.2 q.1, q.2.1, c1 q.2.2 -
        (1 - (p.1 : ℝ)) • (cL q.2.2 • Pi.single (Fin.last G.stab) 1)) +
      (1 - (p.1 : ℝ)) • (⟪(p.2 : V), q.1.1⟫ • O p.2),
      ((1 - (p.1 : ℝ)) * ε) * cL q.2.2 + (p.1 : ℝ) * ⟪(p.2 : V), q.1.1⟫, 0) := fun _ _ => rfl
  set β0 : C(closedBall (0 : V) 1, X) := ⟨fun y => G.map (cocoreMap τ.handle (0, R y.1)),
    G.map.continuous.comp ((contMDiffOn_cocoreMap τ.handle).continuousOn.comp_continuous
      (continuous_const.prodMk (R.continuous.comp continuous_subtype_val)) fun y =>
        mem_cocoreDomain (Rn _ (mem_closedBall_zero_iff.1 y.2)))⟩ with hβ0
  have hβ : ∀ z, β0 (sphereToBall z) = Q.map (f (z, 0)) := fun z =>
    (congrArg G.map (base z)).trans (G.map_upper _)
  have Ψ0c : Continuous Ψ0 := by
    refine continuous_clm_apply.2 fun q => ?_
    simp only [Ψ0a]
    have t := continuous_cocoreDer τ.handle (y := fun y : closedBall (0 : V) 1 => R y.1)
      (v := fun _ : closedBall (0 : V) 1 => (B0 q.1.2, R q.1.1))
      (R.continuous.comp continuous_subtype_val) continuous_const
      (fun y => Rn _ (mem_closedBall_zero_iff.1 y.2))
    exact (bsp.continuous.comp (G.framing.continuous.comp (t.prodMk
      (continuous_const (y := (q.2.1, cI q.2.2)))))).prodMk continuous_const
  have Ψ1c : Continuous Ψ1 := by
    refine continuous_clm_apply.2 fun q => ?_
    simp only [Ψ1a]
    have s1 : Continuous fun p : I × HandleSphere (k + 1) => 1 - (p.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have r : Continuous fun p : I × HandleSphere (k + 1) => ⟪(p.2 : V), q.1.1⟫ :=
      (continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ) continuous_const
    have d : Continuous fun p : I × HandleSphere (k + 1) => c1 q.2.2 -
        (1 - (p.1 : ℝ)) • (cL q.2.2 • (Pi.single (Fin.last G.stab) 1 : Fin (G.stab + 1) → ℝ)) :=
      continuous_const.sub (s1.smul continuous_const)
    have F1 : Continuous fun p : I × HandleSphere (k + 1) => FF (f (p.2, 0))
        (Df p.2 q.1, q.2.1, c1 q.2.2 - (1 - (p.1 : ℝ)) •
          (cL q.2.2 • Pi.single (Fin.last G.stab) 1)) :=
      Fu.continuous.comp (((FDc q.1).comp continuous_snd).prodMk
        ((continuous_const (y := q.2.1)).prodMk d))
    exact (F1.add (s1.smul (r.smul (Oc.comp continuous_snd)))).prodMk
      ((((s1.mul continuous_const).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul r)).prodMk continuous_const)
  have h01 : ∀ z, Ψ0 (sphereToBall z) = Ψ1 (0, z) := by
    intro z
    refine ContinuousLinearMap.ext fun q => ?_
    rw [Ψ0a, Ψ1a]
    change (bsp (GF (cocoreMap τ.handle (0, R z.1)) (A z.1 q.1, q.2.1, cI q.2.2)),
      ε * cL q.2.2, (0 : Fin 0 → ℝ)) = (FF (f (z, 0)) (Df z q.1, q.2.1, c1 q.2.2 -
        (1 - (0 : ℝ)) • (cL q.2.2 • Pi.single (Fin.last G.stab) 1)) +
      (1 - (0 : ℝ)) • (⟪(z : V), q.1.1⟫ • O z),
      ((1 - (0 : ℝ)) * ε) * cL q.2.2 + (0 : ℝ) * ⟪(z : V), q.1.1⟫, 0)
    simp only [sub_zero, one_smul, one_mul, zero_mul, add_zero (ε * cL q.2.2)]
    refine Prod.ext ?_ rfl
    have last0 : (c1 q.2.2 - cL q.2.2 • (Pi.single (Fin.last G.stab) 1 : Fin (G.stab + 1) → ℝ))
        (Fin.last G.stab) = 0 := by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact sub_self _
    have init : (fun i : Fin G.stab =>
        (c1 q.2.2 - cL q.2.2 • (Pi.single (Fin.last G.stab) 1 : Fin (G.stab + 1) → ℝ))
          i.castSucc) = cI q.2.2 := by
      funext i
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero,
        sub_zero]
      rfl
    change bsp (GF (cocoreMap τ.handle (0, R z.1)) (A z.1 q.1, q.2.1, cI q.2.2)) =
      FF (f (z, 0)) (Df z q.1, q.2.1, c1 q.2.2 - cL q.2.2 • Pi.single (Fin.last G.stab) 1) +
        ⟪(z : V), q.1.1⟫ • bsp (GF (cocoreMap τ.handle (0, R z.1)) (N z, 0, 0))
    rw [hF, last0, init]
    simp only [zero_smul, add_zero (du (f (z, 0)) (Df z q.1))]
    rw [← Gbase _ _ (base z) (du (f (z, 0)) (Df z q.1)) q.2.1 (cI q.2.2), ← map_smul,
      ← map_add, ← map_smul, ← map_add]
    refine congrArg bsp (congrArg _ ?_)
    rw [polar]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change q.2.1 = q.2.1 + ⟪(z : V), q.1.1⟫ • (0 : Fin ξ.amb → ℝ)
      simp only [smul_zero, add_zero]
    · change cI q.2.2 = cI q.2.2 + ⟪(z : V), q.1.1⟫ • (0 : Fin G.stab → ℝ)
      simp only [smul_zero, add_zero]
  have Ψ0p : ∀ y h w d, Ψ0 y (h, ξ.proj (β0 y) w, d) = Ψ0 y (h, w, d) := by
    intro y h w d
    rw [Ψ0a, Ψ0a]
    exact congrArg (fun t => (bsp t, ε * cL d, (0 : Fin 0 → ℝ))) (Gp _ _ _ _)
  have Ψ1p : ∀ p h w d, Ψ1 p (h, ξ.proj (Q.map (f (p.2, 0))) w, d) = Ψ1 p (h, w, d) := by
    intro p h w d
    rw [Ψ1a, Ψ1a]
    exact congrArg (fun t => (t + (1 - (p.1 : ℝ)) • (⟪(p.2 : V), h.1⟫ • O p.2),
      ((1 - (p.1 : ℝ)) * ε) * cL d + (p.1 : ℝ) * ⟪(p.2 : V), h.1⟫, (0 : Fin 0 → ℝ)))
      (Fp _ _ _ _)
  have Ψ0b : ∀ y, BijOn (Ψ0 y) {p | ξ.proj (β0 y) p.2.1 = p.2.1} univ := by
    intro y
    have yb : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    refine ⟨fun _ _ => mem_univ _, fun q hq q' hq' h => ?_, fun t _ => ?_⟩
    · rw [Ψ0a, Ψ0a] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have j := (Gb (cocoreMap τ.handle (0, R y.1))).injOn
        (x₁ := (A y.1 q.1, q.2.1, cI q.2.2)) hq (x₂ := (A y.1 q'.1, q'.2.1, cI q'.2.2)) hq'
        (bsp.injective h1)
      obtain ⟨j1, j2⟩ := Prod.ext_iff.1 j
      obtain ⟨j2, j3⟩ := Prod.ext_iff.1 j2
      have l : cL q.2.2 = cL q'.2.2 := mul_left_cancel₀ ε0 (congrArg Prod.fst h2)
      refine Prod.ext ((Ab y.1 yb).injective j1) (Prod.ext j2 (funext fun i => ?_))
      change Fin (G.stab + 1) at i
      induction i using Fin.lastCases with
      | last => exact l
      | cast i => exact congrFun j3 i
    · obtain ⟨p, hp, e⟩ := (Gb (cocoreMap τ.handle (0, R y.1))).surjOn (mem_univ (bsp.symm t.1))
      obtain ⟨x, hx⟩ := (Ab y.1 yb).surjective p.1
      set d : Fin (G.stab + 1 + 0) → ℝ := Fin.snoc (α := fun _ => ℝ) p.2.2 (t.2.1 / ε) with hd
      have dI : cI d = p.2.2 := funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
      have dL : cL d = t.2.1 / ε := Fin.snoc_last (α := fun _ => ℝ) _ _
      refine ⟨(x, p.2.1, d), hp, ?_⟩
      rw [Ψ0a]
      refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
      · change bsp (GF (cocoreMap τ.handle (0, R y.1)) (A y.1 x, p.2.1, cI d)) = t.1
        rw [hx, dI, e, ContinuousLinearEquiv.apply_symm_apply]
      · change ε * cL d = t.2.1
        rw [dL, mul_div_cancel₀ _ ε0]
  have Ψ1b : ∀ p, BijOn (Ψ1 p) {q | ξ.proj (Q.map (f (p.2, 0))) q.2.1 = q.2.1} univ := by
    rintro ⟨t, z⟩
    have P := bijective_polarDeriv_radial hfl z
    obtain ⟨τv, os⟩ : ∃ τv : Fin (2 * k + 1) → ℝ,
        FF (f (z, 0)) (τv, 0, Pi.single (Fin.last G.stab) (lam z)) = O z := ⟨_, (pres z).1⟩
    have t0 : (0 : ℝ) ≤ t := t.2.1
    refine ⟨fun _ _ => mem_univ _, fun q hq q' hq' h => ?_, fun w _ => ?_⟩
    · have sub : Ψ1 (t, z) (q - q') = 0 := by rw [map_sub, h, sub_self]
      have fib : ξ.proj (Q.map (f (z, 0))) (q - q').2.1 = (q - q').2.1 := by
        change ξ.proj (Q.map (f (z, 0))) (q.2.1 - q'.2.1) = q.2.1 - q'.2.1
        rw [map_sub, hq, hq']
      rw [← sub_eq_zero]
      obtain ⟨x, hx⟩ : ∃ x, q - q' = x := ⟨_, rfl⟩
      rw [hx] at sub fib ⊢
      rw [Ψ1a] at sub
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 sub
      have h2' := congrArg Prod.fst h2
      change ((1 - (t : ℝ)) * ε) * cL x.2.2 + (t : ℝ) * ⟪(z : V), x.1.1⟫ = 0 at h2'
      change FF (f (z, 0)) (Df z x.1, x.2.1, c1 x.2.2 -
          (1 - (t : ℝ)) • (cL x.2.2 • Pi.single (Fin.last G.stab) 1)) +
        (1 - (t : ℝ)) • (⟪(z : V), x.1.1⟫ • O z) = 0 at h1
      obtain ⟨r, hr⟩ : ∃ r, ⟪(z : V), x.1.1⟫ = r := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : Fin (G.stab + 1) → ℝ,
          c1 x.2.2 - (1 - (t : ℝ)) • (cL x.2.2 • Pi.single (Fin.last G.stab) 1) = d := ⟨_, rfl⟩
      rw [hr] at h1 h2'
      rw [hd] at h1
      rw [← os, ← map_smul, ← map_smul, ← map_add] at h1
      have j := (Fb (f (z, 0))).injOn
        (x₁ := (Df z x.1, x.2.1, d) + (1 - (t : ℝ)) • r • (τv,
          (0 : Fin ξ.amb → ℝ), Pi.single (Fin.last G.stab) (lam z)))
        (by
          change ξ.proj (Q.map (f (z, 0))) (x.2.1 + (1 - (t : ℝ)) • r • (0 : Fin ξ.amb → ℝ)) =
            x.2.1 + (1 - (t : ℝ)) • r • (0 : Fin ξ.amb → ℝ)
          simp only [smul_zero, add_zero]
          exact fib)
        (x₂ := 0) (map_zero _) (h1.trans (map_zero _).symm)
      obtain ⟨j1, j2⟩ := Prod.ext_iff.1 j
      obtain ⟨j2, j3⟩ := Prod.ext_iff.1 j2
      change Df z x.1 + (1 - (t : ℝ)) • r • τv = 0 at j1
      change x.2.1 + (1 - (t : ℝ)) • r • (0 : Fin ξ.amb → ℝ) = 0 at j2
      change d + (1 - (t : ℝ)) • r • Pi.single (Fin.last G.stab) (lam z) = 0 at j3
      simp only [smul_zero, add_zero] at j2
      have l := congrFun j3 (Fin.last G.stab)
      rw [← hd] at l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply,
        smul_eq_mul, mul_one] at l
      change cL x.2.2 - (1 - (t : ℝ)) * cL x.2.2 + (1 - (t : ℝ)) * (r * lam z) = 0 at l
      obtain ⟨r0, m0⟩ := belt_two_by_two (l := lam z) (e := ε) (r := r) (m := cL x.2.2) t0
        (sign z) (by linear_combination l) (by linear_combination h2')
      simp only [r0, zero_smul, smul_zero, add_zero] at j1
      have x1 : x.1 = 0 := by
        refine P.injective (Prod.ext ?_ ?_)
        · change Df z x.1 = Df z 0
          rw [j1, map_zero]
        · change ⟪(z : V), x.1.1⟫ = ⟪(z : V), (0 : V)⟫
          rw [hr, r0, inner_zero_right]
      refine Prod.ext x1 (Prod.ext j2 (funext fun i => ?_))
      change Fin (G.stab + 1) at i
      induction i using Fin.lastCases with
      | last => exact m0
      | cast i =>
        have l := congrFun j3 i.castSucc
        rw [← hd] at l
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last i), Pi.zero_apply, smul_zero, sub_zero,
          add_zero] at l
        exact l
    · obtain ⟨p, hp, e⟩ := (Fb (f (z, 0))).surjOn (mem_univ w.1)
      obtain ⟨r, m, e1, e2⟩ := belt_solve (l := lam z) (e := ε) (m := p.2.2 (Fin.last G.stab))
        (o := w.2.1) t0 (sign z)
      obtain ⟨x, hx⟩ := P.surjective (p.1 - (1 - (t : ℝ)) • r • τv, r)
      obtain ⟨x1, x2⟩ := Prod.ext_iff.1 hx
      change Df z x = p.1 - (1 - (t : ℝ)) • r • τv at x1
      change ⟪(z : V), x.1⟫ = r at x2
      set d : Fin (G.stab + 1 + 0) → ℝ :=
        Fin.snoc (α := fun _ => ℝ) (fun i => p.2.2 i.castSucc) m with hd
      have dL : cL d = m := by
        change (Fin.snoc (α := fun _ => ℝ) (fun i => p.2.2 i.castSucc) m : Fin (G.stab + 1) → ℝ)
          (Fin.last G.stab) = m
        exact Fin.snoc_last (α := fun _ => ℝ) _ _
      refine ⟨(x, p.2.1, d), hp, ?_⟩
      rw [Ψ1a]
      refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
      · change FF (f (z, 0)) (Df z x, p.2.1, c1 d -
            (1 - (t : ℝ)) • (cL d • Pi.single (Fin.last G.stab) 1)) +
          (1 - (t : ℝ)) • (⟪(z : V), x.1⟫ • O z) = w.1
        rw [x2, ← os, ← map_smul, ← map_smul, ← map_add, ← e]
        refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)))
        · change Df z x + (1 - (t : ℝ)) • r • τv = p.1
          rw [x1, sub_add_cancel]
        · change p.2.1 + (1 - (t : ℝ)) • r • (0 : Fin ξ.amb → ℝ) = p.2.1
          simp only [smul_zero, add_zero]
        · change (c1 d - (1 - (t : ℝ)) • (cL d • Pi.single (Fin.last G.stab) 1) +
            (1 - (t : ℝ)) • r • Pi.single (Fin.last G.stab) (lam z) :
              Fin (G.stab + 1) → ℝ) i = p.2.2 i
          induction i using Fin.lastCases with
          | last =>
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
              smul_eq_mul, mul_one]
            change cL d - (1 - (t : ℝ)) * cL d + (1 - (t : ℝ)) * (r * lam z) = _
            rw [dL, ← e1]
            ring
          | cast i =>
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
              Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero, sub_zero, add_zero]
            change (Fin.snoc (α := fun _ => ℝ) (fun i => p.2.2 i.castSucc) m :
              Fin (G.stab + 1) → ℝ) i.castSucc = p.2.2 i.castSucc
            exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
      · change ((1 - (t : ℝ)) * ε) * cL d + (t : ℝ) * ⟪(z : V), x.1⟫ = w.2.1
        rw [x2, dL, ← e2]
        ring
  have hz : ∀ (z : HandleSphere (k + 1)) (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) (r : ℝ)
      (e : V) (w : Fin ξ.amb → ℝ) (d : Fin (G.stab + 1 + 0) → ℝ),
      Ψ1 (1, z) (((show V from mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, V)
          ((↑) : HandleSphere (k + 1) → V) z v) + r • z.1, e), w, d) =
        (Fu.toFun (f (z, 0)) (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f
          (z, 0) (v, e), w, fun i => d (Fin.castAdd 0 i)), r,
            fun i => d (Fin.natAdd (G.stab + 1) i)) := by
    intro z v r e w d
    change Ψ1 (1, z) ((sphereIncl z v + r • z.1, e), w, d) = _
    rw [Ψ1a]
    change (FF (f (z, 0)) (Df z (sphereIncl z v + r • z.1, e), w, c1 d -
        (1 - (1 : ℝ)) • (cL d • Pi.single (Fin.last G.stab) 1)) +
      (1 - (1 : ℝ)) • (⟪(z : V), sphereIncl z v + r • z.1⟫ • O z),
      ((1 - (1 : ℝ)) * ε) * cL d + (1 : ℝ) * ⟪(z : V), sphereIncl z v + r • z.1⟫,
        (0 : Fin 0 → ℝ)) = _
    simp only [sub_self, zero_smul, add_zero, sub_zero, zero_mul, zero_add, one_mul,
      inner_sphereIncl]
    refine Prod.ext ?_ (Prod.ext rfl (Subsingleton.elim _ _))
    have dv : Df z (sphereIncl z v + r • z.1, e) =
        (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × V) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
          mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) f (z, 0)) (v, e) := by
      refine (polarDeriv_apply hf z _ e).trans ?_
      rw [sphereDeriv_sphereIncl]
    change FF (f (z, 0)) (Df z (sphereIncl z v + r • z.1, e), w, c1 d) = _
    rw [dv]
    rfl
  obtain ⟨γ, hγ, hext⟩ := framingExtendsIn_of_collar Fu f hf0 β0 hβ 0 Ψ0 Ψ0c Ψ0p Ψ0b Ψ1 Ψ1c
    Ψ1p Ψ1b h01 hz
  exact framingExtendsIn_of_stablyHomotopic hQF.symm f hf hfb γ hγ hext

end Novikov.WallSurgery.Odd
