module

public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.HandleHomology

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open HandleHomology

theorem exists_low_generator (k q : ℕ) {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (β₀ : C(Fin (q + 2) → ℝ, HandleHomology.ball (q + 2) ε))
    (hβ : ∀ v, chartEquiv q (β₀ v).1 = ballRetraction (q + 2) r hr v)
    (hβm : MapsTo β₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε))
    (hap : MapsTo (ContinuousMap.id (HandleHomology.ball (q + 2) ε)) (annulus (q + 2) ε)
      (punctured (q + 2) ε)) :
    ∃ γ : Relative.Homology ℤ (annulus (q + 2) ε) (q + 2),
      (Relative.inducedMap ℤ (annulus (q + 2) ε) (punctured (q + 2) ε) (ContinuousMap.id _)
          hap).homologyMap (q + 2) γ =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε) β₀
          hβm).homologyMap (q + 2) (localStandardClass (q + 2)) ∧
      ∃ e : Relative.Homology ℤ (modelSub k (q + 2) ε) (q + 2) ≃ₗ[ℤ] ℤ,
        ∀ h : MapsTo (modelInclusion k (q + 2) hε) (annulus (q + 2) ε) (modelSub k (q + 2) ε),
          e.symm 1 = (Relative.inducedMap ℤ (annulus (q + 2) ε) (modelSub k (q + 2) ε)
            (modelInclusion k (q + 2) hε) h).homologyMap (q + 2) γ := by
  obtain ⟨hap', hqa⟩ := quasiIso_annulus (q + 2) hε
  obtain ⟨hmi, hqm⟩ := quasiIso_model k (q + 2) hε
  set A := LinearEquiv.ofBijective _ (hqa (q + 2)) with hA
  set Mm := LinearEquiv.ofBijective _ (hqm (q + 2)) with hMm
  let ι : C(HandleHomology.ball (q + 2) ε, Fin (q + 2) → ℝ) :=
    ⟨fun u => chartEquiv q u.1, (chartEquiv q).continuous.comp continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := by
    have ho : IsOpen (HandleHomology.ball (q + 2) ε) :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    exact (chartEquiv q).toHomeomorph.isOpenEmbedding.comp ho.isOpenEmbedding_subtypeVal
  have hcover : range ι ∪ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_cases hv : v = 0
    · refine Or.inl ⟨⟨0, ?_⟩, ?_⟩
      · change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 < 2 * ε
        rw [norm_zero]
        linarith
      · change chartEquiv q 0 = v
        rw [map_zero, hv]
    · exact Or.inr hv
  have hpre : ι ⁻¹' ({0}ᶜ) = punctured (q + 2) ε :=
    Set.ext fun u => not_congr (chartEquiv q).map_eq_zero_iff
  have hιm : MapsTo ι (punctured (q + 2) ε) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) := fun u hu => by
    rwa [← hpre] at hu
  have hex : Bijective ((Relative.inducedMap ℤ (punctured (q + 2) ε)
      ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ι hιm).homologyMap (q + 2)) := by
    have h := Relative.excision ℤ ι (isOpen_compl_singleton (x := (0 : Fin (q + 2) → ℝ))) hι hcover
    have key : ∀ W : Set (HandleHomology.ball (q + 2) ε), ι ⁻¹' ({0}ᶜ) = W →
        ∀ hW : MapsTo ι W ({0}ᶜ : Set (Fin (q + 2) → ℝ)),
          Bijective ((Relative.inducedMap ℤ W ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ι hW).homologyMap
            (q + 2)) := by
      rintro _ rfl _
      exact h (q + 2)
    exact key _ hpre hιm
  set X := LinearEquiv.ofBijective _ hex with hX
  set κ := (A.trans X).trans (RealLocalHomology.Cycles.topEquiv (q + 2)) with hκ
  set γ := A.symm ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε) β₀
    hβm).homologyMap (q + 2) (localStandardClass (q + 2))) with hγ
  have hAγ := A.apply_symm_apply ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ))
    (punctured (q + 2) ε) β₀ hβm).homologyMap (q + 2) (localStandardClass (q + 2)))
  have hκγ : κ γ = 1 := by
    change RealLocalHomology.Cycles.topEquiv (q + 2) (X (A γ)) = 1
    rw [hγ, hAγ]
    have e : ι.comp β₀ = ballRetraction (q + 2) r hr := ContinuousMap.ext fun v => hβ v
    have h₁ : X ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε) β₀
        hβm).homologyMap (q + 2) (localStandardClass (q + 2))) =
        punctureHomologyMap (ballRetraction (q + 2) r hr) (punctureMap_ballRetraction _ _ _)
          (q + 2) (localStandardClass (q + 2)) := by
      refine (WallSurgery.Odd.relativeMap_comp _ _ _ β₀ ι hβm hιm (q + 2) _).trans ?_
      exact WallSurgery.Odd.relativeMap_congr _ _ _ _ e _ (punctureMap_ballRetraction _ _ _) _ _
    rw [h₁, punctureHomologyMap_eq_localDegree_smul, localDegree_ballRetraction, one_smul,
      localStandardClass, LinearEquiv.apply_symm_apply]
  refine ⟨γ, hAγ, Mm.symm.trans κ, fun h => ?_⟩
  change Mm (κ.symm 1) = _
  rw [← hκγ, κ.symm_apply_apply]
  rfl

theorem exists_high_generator (k q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z₀ : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz₀ : ∀ w, ∃ m : ℤ, w = m • z₀)
    (sph : C(HandleSphere (q + 3), annulus (q + 3) ε))
    (ρ : C(annulus (q + 3) ε, HandleSphere (q + 3))) (hρ : ∀ a, ρ (sph a) = a) :
    ∃ (zc : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (y : Chains ℤ (HandleHomology.ball (q + 3) ε) (q + 3))
      (hzc : (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) zc ∈
        (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
      (hy : (supportedComplex ℤ (annulus (q + 3) ε)).projection.f (q + 3) y ∈
        (Relative.complex ℤ (annulus (q + 3) ε)).cycles (q + 3)),
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hzc = z₀ ∧
      boundary ℤ (q + 2) y = push ℤ ((ContinuousMap.mk (Subtype.val : annulus (q + 3) ε →
        HandleHomology.ball (q + 3) ε) continuous_subtype_val).comp sph) (q + 2) zc ∧
      ∃ (e : Relative.Homology ℤ (modelSub k (q + 3) ε) (q + 3) ≃ₗ[ℤ] ℤ) (w : ℤˣ),
        ∀ h : MapsTo (modelInclusion k (q + 3) hε) (annulus (q + 3) ε) (modelSub k (q + 3) ε),
          e.symm 1 = (w : ℤ) • (Relative.inducedMap ℤ (annulus (q + 3) ε) (modelSub k (q + 3) ε)
            (modelInclusion k (q + 3) hε) h).homologyMap (q + 3)
              ((Relative.complex ℤ (annulus (q + 3) ε)).cycleClass _ hy) := by
  set val : C((annulus (q + 3) ε), HandleHomology.ball (q + 3) ε) := ⟨Subtype.val, continuous_subtype_val⟩ with hval
  have : ContractibleSpace (HandleHomology.ball (q + 3) ε) := by
    have h : HandleHomology.ball (q + 3) ε = Metric.ball (0 : EuclideanSpace ℝ (Fin (q + 3)))
        (Real.sqrt (2 * ε)) := by
      ext u
      rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
      rfl
    rw [h]
    exact (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self (Real.sqrt_pos.mpr (by linarith))⟩
  obtain ⟨cz, hcz, hcz'⟩ := (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).exists_representative
    (q + 2) z₀
  obtain ⟨zc, hzc'⟩ := (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).shortExact.surjective
    (q + 2) cz
  obtain ⟨zc, rfl⟩ : ∃ z : Chains ℤ (HandleSphere (q + 3)) (q + 2), z = zc := ⟨zc, rfl⟩
  subst hzc'
  have hbz : boundary ℤ (q + 1) zc = 0 := by
    have h : boundary ℤ (q + 1) zc ∈
        supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1) :=
      (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection_mem_cycles.mp hcz
    have h₀ : supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1) = ⊥ := by
      have : IsEmpty (SingularSimplex (∅ : Set (HandleSphere (q + 3))) (q + 1)) :=
        ⟨fun σ => (σ (Classical.arbitrary _)).2⟩
      have : Subsingleton (Chains ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1)) :=
        Finsupp.uniqueOfLeft.instSubsingleton
      refine (range_push_inclusion ℤ (∅ : Set (HandleSphere (q + 3)))).symm.trans ?_
      exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun a => by
        rw [Subsingleton.elim a 0, map_zero, map_zero])
    rw [h₀] at h
    exact (Submodule.mem_bot ℤ).mp h
  set zs := push ℤ (val.comp sph) (q + 2) zc with hzs
  have hzscyc : boundary ℤ (q + 1) zs = 0 := by
    rw [hzs, ← push_boundary, hbz, map_zero]
  obtain ⟨y, hy⟩ : ∃ y : Chains ℤ (HandleHomology.ball (q + 3) ε) (q + 3),
      boundary ℤ (q + 2) y = zs := by
    have h : Subsingleton ((singularComplex ℤ (HandleHomology.ball (q + 3) ε)).Homology (q + 2)) :=
      subsingleton_of_contractible ℤ (q + 1)
    exact (Complex.subsingleton_homology_iff _ _).mp h
      (show zs ∈ (singularComplex ℤ (HandleHomology.ball (q + 3) ε)).cycles (q + 2) from hzscyc)
  have hzsA : zs ∈ supportedIn ℤ (annulus (q + 3) ε) (q + 2) := by
    rw [hzs, ← push_comp]
    refine (range_push_inclusion ℤ (annulus (q + 3) ε)).le ?_
    exact ⟨push ℤ sph (q + 2) zc, rfl⟩
  have hycyc : (supportedComplex ℤ (annulus (q + 3) ε)).projection.f (q + 3) y ∈
      (Relative.complex ℤ (annulus (q + 3) ε)).cycles (q + 3) := by
    refine (supportedComplex ℤ (annulus (q + 3) ε)).projection_mem_cycles.mpr ?_
    change boundary ℤ (q + 2) y ∈ supportedIn ℤ (annulus (q + 3) ε) (q + 2)
    rw [hy]
    exact hzsA
  refine ⟨zc, y, hcz, hycyc, hcz', hy, ?_⟩
  set γ := (Relative.complex ℤ (annulus (q + 3) ε)).cycleClass _ hycyc with hγ
  have SE := (supportedComplex ℤ (annulus (q + 3) ε)).shortExact
  have hball : ∀ n, Subsingleton ((singularComplex ℤ (HandleHomology.ball (q + 3) ε)).Homology
      (n + 1)) := fun n => subsingleton_of_contractible ℤ n
  have hδ : Bijective (SE.connecting (q + 2)) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := (SE.exact_right (q + 2) z).mp hz
      have := hball (q + 2)
      rw [Subsingleton.elim a 0, map_zero]
    · have := hball (q + 1)
      exact (SE.exact_left (q + 2) z).mp (Subsingleton.elim _ _)
  set Δ := LinearEquiv.ofBijective _ hδ with hΔ
  set Se := Relative.subspaceEquiv ℤ (annulus (q + 3) ε) (q + 2) with hSe
  obtain ⟨hmi, hqm⟩ := quasiIso_model k (q + 3) hε
  set Mm := LinearEquiv.ofBijective _ (hqm (q + 3)) with hMm
  obtain ⟨E₃⟩ := nonempty_modelHomologyEquiv k (q + 3) hε (by omega)
  set Z := chartCoordinates q (Classical.arbitrary (HandleSphere (q + 3))) with hZ
  have hPbij : Bijective ((supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.homologyMap
      (q + 2)) := by
    have h₀ : ∀ m, Subsingleton (Homology ℤ (∅ : Set (HandleSphere (q + 3))) m) := by
      intro m
      have : Subsingleton (Chains ℤ (∅ : Set (HandleSphere (q + 3))) m) := by
        have : IsEmpty (SingularSimplex (∅ : Set (HandleSphere (q + 3))) m) :=
          ⟨fun σ => (σ (Classical.arbitrary _)).2⟩
        exact Finsupp.uniqueOfLeft.instSubsingleton
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ (∅ : Set (HandleSphere (q + 3)))).exists_representative
        m z
      have e : c = 0 := this.elim c 0
      subst e
      exact Complex.cycleClass_zero _ m hc
    exact bijective_projection_sphere q _ (h₀ _) (h₀ _)
  set P := LinearEquiv.ofBijective _ hPbij with hP
  set R₁ := Homology.map ℤ ρ (q + 2) with hR
  set S₁ := Homology.map ℤ sph (q + 2) with hS
  have hRS : ∀ w, R₁ (S₁ w) = w := by
    intro w
    have e : ρ.comp sph = ContinuousMap.id _ := ContinuousMap.ext hρ
    have h := LinearMap.congr_fun ((Homology.map_comp ℤ sph ρ (q + 2)).symm.trans
      (by rw [e, Homology.map_id])) w
    exact h
  have hRbij : Bijective R₁ := by
    refine ⟨?_, fun w => ⟨S₁ w, hRS w⟩⟩
    set I : Homology ℤ (annulus (q + 3) ε) (q + 2) ≃ₗ[ℤ] ℤ := (Se.trans Δ.symm).trans (Mm.trans E₃) with hI
    set J : Homology ℤ (HandleSphere (q + 3)) (q + 2) ≃ₗ[ℤ] ℤ := P.trans Z with hJ
    set F : ℤ →ₗ[ℤ] ℤ := J.toLinearMap ∘ₗ R₁ ∘ₗ I.symm.toLinearMap with hF
    have hFs : Surjective F := fun t => by
      refine ⟨I (S₁ (J.symm t)), ?_⟩
      change J (R₁ (I.symm (I (S₁ (J.symm t))))) = t
      rw [I.symm_apply_apply, hRS, J.apply_symm_apply]
    have hFi : Injective F := by
      obtain ⟨m, hm⟩ := hFs 1
      have hlin : ∀ t : ℤ, F t = t * F 1 := by
        intro t
        have h := map_zsmul F t (1 : ℤ)
        rwa [zsmul_eq_mul, mul_one, Int.cast_id, zsmul_eq_mul, Int.cast_id] at h
      rw [hlin] at hm
      intro a b h
      rw [hlin a, hlin b] at h
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hm) h
    intro a b h
    have h' : F (I a) = F (I b) := by
      change J (R₁ (I.symm (I a))) = J (R₁ (I.symm (I b)))
      rw [I.symm_apply_apply, I.symm_apply_apply, h]
    exact I.injective (hFi h')
  set Re := LinearEquiv.ofBijective R₁ hRbij with hRe
  set κ := ((Δ.trans Se.symm).trans Re).trans P with hκ
  have hz₁ : zc ∈ (singularComplex ℤ (HandleSphere (q + 3))).cycles (q + 2) := hbz
  have hzA : push ℤ sph (q + 2) zc ∈ (singularComplex ℤ (annulus (q + 3) ε)).cycles (q + 2) :=
    (OAI.Topology.SingularHomology.inducedMap ℤ sph).maps_cycles hz₁
  have hw : Se (S₁ ((singularComplex ℤ (HandleSphere (q + 3))).cycleClass _ hz₁)) = Δ γ := by
    set x : (supportedComplex ℤ (annulus (q + 3) ε)).complex.M (q + 2) := ⟨zs, hzsA⟩ with hx
    have hf : (supportedComplex ℤ (annulus (q + 3) ε)).inclusion.f (q + 2) x =
        (singularComplex ℤ (HandleHomology.ball (q + 3) ε)).d (q + 2) y := hy.symm
    have h₁ : SE.connecting (q + 2) γ = (supportedComplex ℤ (annulus (q + 3) ε)).complex.cycleClass x
        (SE.preimage_cycle (q + 2) x y hf) := SE.connecting_apply hf
    have h₂ : Se (S₁ ((singularComplex ℤ (HandleSphere (q + 3))).cycleClass _ hz₁)) =
        (supportedComplex ℤ (annulus (q + 3) ε)).complex.cycleClass
          ((Chains.subspaceMap ℤ (annulus (q + 3) ε)).f (q + 2) (push ℤ sph (q + 2) zc))
          ((Chains.subspaceMap ℤ (annulus (q + 3) ε)).maps_cycles hzA) := rfl
    refine h₂.trans (Eq.trans ?_ h₁.symm)
    refine congrArg ((supportedComplex ℤ (annulus (q + 3) ε)).complex.quotientMap (q + 2))
      (Subtype.ext (Subtype.ext ?_))
    change push ℤ (Chains.inclusion (annulus (q + 3) ε)) (q + 2) (push ℤ sph (q + 2) zc) = zs
    rw [hzs, push_comp]
    rfl
  have hPz : P ((singularComplex ℤ (HandleSphere (q + 3))).cycleClass _ hz₁) = z₀ := by
    rw [← hcz']
    rfl
  have hκγ : κ γ = z₀ := by
    change P (R₁ (Se.symm (Δ γ))) = z₀
    rw [← hw, Se.symm_apply_apply, hRS, hPz]
  have hZu : IsUnit (Z z₀) := by
    obtain ⟨m, hm⟩ := hz₀ (Z.symm 1)
    have h := congrArg Z hm
    rw [Z.apply_symm_apply, map_zsmul, zsmul_eq_mul, Int.cast_id] at h
    exact IsUnit.of_mul_eq_one_right _ h.symm
  refine ⟨Mm.symm.trans (κ.trans Z), hZu.unit, fun h => ?_⟩
  change Mm ((κ.trans Z).symm 1) = (hZu.unit : ℤ) • Mm γ
  rw [← map_zsmul]
  congr 1
  refine (κ.trans Z).symm_apply_eq.mpr ?_
  rw [map_zsmul]
  change 1 = (hZu.unit : ℤ) • Z (κ γ)
  rw [hκγ, zsmul_eq_mul, Int.cast_id, IsUnit.unit_spec]
  rcases Int.isUnit_iff.mp hZu with h | h <;> rw [h] <;> rfl

end Novikov.SmoothCobordism.Slide.Inverse
