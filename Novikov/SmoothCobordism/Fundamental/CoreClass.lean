module

public import Novikov.SmoothCobordism.Fundamental.CoreDisc

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

instance (n : ℕ) : SimplyConnectedSpace (Disc n) :=
  have : ContractibleSpace (Disc n) := (convex_closedBall _ _).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  inferInstance

instance (n : ℕ) : LocallyPathConnectedSpace (Disc n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).locallyPathConnectedSpace

theorem Marking.exists_coreMap_full [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (i : Fin α) :
    ∃ F : C(Disc (q + 3), PathCover x), m.IsCoreMap i F ∧ Injective (fun w => (F w).1) ∧
      ((∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high i) → f z < m.value) →
        ∀ y ∈ ξ.leftHandSet (m.high i), m.value ≤ f y → ∃ w, (F w).1 = y) ∧
      ∀ w, f (F w).1 = m.value → w ∈ discSphere (q + 3) := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  obtain ⟨G, hbdy, hGl, hGi, hGs⟩ := m.exists_coreDisc i
  obtain ⟨F, ⟨h₀, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts G
    (sphereIncl (q + 3) m.spherePoint)
    ⟨m.level.incl (m.sphere i m.spherePoint), Path.Homotopic.Quotient.mk (m.arc i)⟩
    (hbdy m.spherePoint).symm
  have hp : ∀ z, (F z).1 = G z := fun z => congrFun hF z
  refine ⟨F, ⟨fun y ρ => ?_, fun z => ?_⟩, fun a b h => hGi ?_, fun hb y hy hv => ?_,
    fun w hw => ?_⟩
  · exact pathCover_lift_apply (x := x) (F.comp (sphereIncl (q + 3)))
      ⟨m.level.incl ∘ m.sphere i, m.continuous_incl_sphere i⟩
      (fun w => (hp _).trans (hbdy w)) ρ (m.arc i) h₀
  · rw [hp]
    exact hGl z
  · exact (hp a).symm.trans (h.trans (hp b))
  · obtain ⟨w, hw⟩ := hGs hb y hy hv
    exact ⟨w, (hp w).trans hw⟩
  · rw [hp] at hw
    obtain ⟨o, ho⟩ : G w ∈ range m.level.incl := by
      rw [m.level.range_eq]
      exact hw
    obtain ⟨y, hy⟩ : o ∈ range (m.sphere i) := by
      rw [m.range_sphere]
      change m.level.incl o ∈ ξ.leftHandSet (m.high i)
      rw [ho]
      exact (hGl w).1
    have e : G (sphereIncl _ y) = G w := by rw [hbdy, hy, ho]
    rw [← hGi e]
    exact mem_sphere_zero_iff_norm.1 y.2

theorem Marking.mapsTo_coreMap [ConnectedSpace c.total] (m : Marking ξ q s α β x) (i : Fin α)
    (F : C(Disc (q + 3), PathCover x)) (hF : m.IsCoreMap i F) :
    MapsTo F (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ m.value}) := by
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  intro z hz
  have e : z = sphereIncl (q + 3) ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩ := rfl
  rw [e]
  change f (F (sphereIncl (q + 3) _)).1 ≤ m.value
  rw [hF.1 _ (PathConnectedSpace.somePath m.spherePoint _)]
  exact (show m.level.incl _ ∈ f.toFun ⁻¹' {m.value} from
    m.level.range_eq ▸ mem_range_self _).le

theorem supportedIn_empty_eq_bot (X : Type u) [TopologicalSpace X] (n : ℕ) :
    supportedIn ℤ (∅ : Set X) n = ⊥ := by
  have h : simplicesIn (∅ : Set X) n = ∅ := eq_empty_of_forall_notMem fun t h => h (vertex 0)
  change Finsupp.supported ℤ ℤ (simplicesIn (∅ : Set X) n) = ⊥
  rw [h, Finsupp.supported_empty]

theorem push_sphereIncl_mem (q n : ℕ) (b : Chains ℤ (HandleSphere (q + 3)) n) :
    push ℤ (sphereIncl (q + 3)) n b ∈ supportedIn ℤ (discSphere (q + 3)) n := by
  refine push_supportedIn ℤ (sphereIncl (q + 3)) (A := univ) (fun y _ => ?_) _
    (mem_supportedIn_univ b)
  exact mem_sphere_zero_iff_norm.1 y.2

theorem cycle_disc (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (d : Chains ℤ (Disc (q + 3)) (q + 3))
    (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a) :
    (Submodule.Quotient.mk d : (Relative.complex ℤ (discSphere (q + 3))).M (q + 3)) ∈
      (Relative.complex ℤ (discSphere (q + 3))).cycles (q + 3) := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  change boundary ℤ (q + 2) d ∈ supportedIn ℤ (discSphere (q + 3)) (q + 2)
  rw [hd]
  exact push_sphereIncl_mem q _ a

theorem exists_discFilling (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (ha : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2)) :
    ∃ d : Chains ℤ (Disc (q + 3)) (q + 3),
      boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a := by
  have hda : boundary ℤ (q + 1) a = 0 := by
    have h : boundary ℤ (q + 1) a ∈ supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1) :=
      (Submodule.Quotient.mk_eq_zero _).1 ha
    rw [supportedIn_empty_eq_bot] at h
    exact (Submodule.mem_bot ℤ).1 h
  have : ContractibleSpace (Disc (q + 3)) := (convex_closedBall _ _).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hcyc : push ℤ (sphereIncl (q + 3)) (q + 2) a ∈
      (singularComplex ℤ (Disc (q + 3))).cycles (q + 2) :=
    (OAI.Topology.SingularHomology.inducedMap ℤ (sphereIncl (q + 3))).maps_cycles
      (show a ∈ (singularComplex ℤ (HandleSphere (q + 3))).cycles (q + 2) from hda)
  have : Subsingleton ((singularComplex ℤ (Disc (q + 3))).Homology (q + 2)) :=
    Chains.subsingleton_of_contractible ℤ (q + 1)
  exact ((singularComplex ℤ (Disc (q + 3))).cycleClass_eq_zero_iff hcyc).1 (Subsingleton.elim _ _)

theorem disc_class_smul {a a' : Chains ℤ (HandleSphere (q + 3)) (q + 2)}
    (ha : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (ha' : (Submodule.Quotient.mk a' : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    {d d' : Chains ℤ (Disc (q + 3)) (q + 3)}
    (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a)
    (hd' : boundary ℤ (q + 2) d' = push ℤ (sphereIncl (q + 3)) (q + 2) a') (n : ℤ)
    (hcl : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha' =
      n • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha) :
    (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a' d' hd') =
      n • (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a d hd) := by
  have hsub : (Submodule.Quotient.mk (a' - n • a) :
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M (q + 2)) ∈
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2) :=
    Submodule.sub_mem _ ha' (zsmul_mem ha n)
  have h0 : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hsub = 0 := by
    have e : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hsub =
        (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha' -
          n • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha := rfl
    rw [e, hcl, sub_self]
  obtain ⟨bb, hbb⟩ :=
    ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass_eq_zero_iff hsub).1 h0
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective
    (supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 3)) bb
  have hb : boundary ℤ (q + 2) b = a' - n • a := by
    have h : boundary ℤ (q + 2) b - (a' - n • a) ∈
        supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2) :=
      (Submodule.Quotient.eq _).1 hbb
    rw [supportedIn_empty_eq_bot] at h
    exact sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 h)
  have : ContractibleSpace (Disc (q + 3)) := (convex_closedBall _ _).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have hz : d' - n • d - push ℤ (sphereIncl (q + 3)) (q + 3) b ∈
      (singularComplex ℤ (Disc (q + 3))).cycles (q + 3) := by
    change boundary ℤ (q + 2) (d' - n • d - push ℤ (sphereIncl (q + 3)) (q + 3) b) = 0
    rw [map_sub, map_sub, map_zsmul, hd, hd', ← push_boundary, hb, map_sub, map_zsmul, sub_self]
  have : Subsingleton ((singularComplex ℤ (Disc (q + 3))).Homology (q + 3)) :=
    Chains.subsingleton_of_contractible ℤ (q + 2)
  obtain ⟨w, hw⟩ : ∃ w : Chains ℤ (Disc (q + 3)) (q + 4),
      boundary ℤ (q + 3) w = d' - n • d - push ℤ (sphereIncl (q + 3)) (q + 3) b :=
    ((singularComplex ℤ (Disc (q + 3))).cycleClass_eq_zero_iff hz).1 (Subsingleton.elim _ _)
  have hdiff : (Submodule.Quotient.mk (d' - n • d) :
      (Relative.complex ℤ (discSphere (q + 3))).M (q + 3)) ∈
      (Relative.complex ℤ (discSphere (q + 3))).cycles (q + 3) :=
    Submodule.sub_mem _ (cycle_disc a' d' hd') (zsmul_mem (cycle_disc a d hd) n)
  have h1 : (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ hdiff = 0 := by
    refine ((Relative.complex ℤ (discSphere (q + 3))).cycleClass_eq_zero_iff hdiff).2
      ⟨Submodule.Quotient.mk w, ?_⟩
    refine (Submodule.Quotient.eq (supportedIn ℤ (discSphere (q + 3)) (q + 3))).2 ?_
    change boundary ℤ (q + 3) w - (d' - n • d) ∈ supportedIn ℤ (discSphere (q + 3)) (q + 3)
    rw [hw, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (push_sphereIncl_mem q _ b)
  exact sub_eq_zero.1 h1

theorem exists_orientedCycle (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2)))
    (HandleSphere (q + 3))) :
    ∃ (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (ha : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
        (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2)),
      (∀ y, pointRestriction q y
          ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha) =
        (o.sign y : ℤ) • chartClass q y) ∧
      ∀ z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
        ∃ n : ℤ, z = n • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha := by
  obtain ⟨z₀, sg, w, hgen, hres, hsign⟩ := exists_sphere_class q o
  set z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2) := (w : ℤ) • z₀ with hz
  have hzr : ∀ y, pointRestriction q y z = (o.sign y : ℤ) • chartClass q y := by
    intro y
    have h : sg y = (w : ℤ) * (o.sign y : ℤ) := by
      rw [← hsign y, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    rw [hz, map_zsmul, hres, smul_smul, h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  obtain ⟨aq, ha, haz⟩ :=
    (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).exists_representative (q + 2) z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective
    (supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2)) aq
  refine ⟨a, ha, fun y => (congrArg (pointRestriction q y) haz).trans (hzr y), fun t => ?_⟩
  obtain ⟨n, hn⟩ := hgen t
  refine ⟨n * w, hn.trans (((congrArg ((n * (w : ℤ)) • ·) haz).trans ?_)).symm⟩
  rw [hz, smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

theorem exists_discClass_eq {a : Chains ℤ (HandleSphere (q + 3)) (q + 2)}
    (ha : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (hgen : ∀ z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      ∃ n : ℤ, z = n • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha)
    {d : Chains ℤ (Disc (q + 3)) (q + 3)}
    (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a) :
    ∃ ε : ℤˣ, (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a d hd) =
      (ε : ℤ) • discClass (q + 3) (by omega) := by
  obtain ⟨dq, hdq, hdc⟩ := (Relative.complex ℤ (discSphere (q + 3))).exists_representative (q + 3)
    (discClass (q + 3) (by omega))
  obtain ⟨d', rfl⟩ := Submodule.Quotient.mk_surjective
    (supportedIn ℤ (discSphere (q + 3)) (q + 3)) dq
  have hb : boundary ℤ (q + 2) d' ∈ supportedIn ℤ (discSphere (q + 3)) (q + 2) :=
    (Submodule.Quotient.mk_eq_zero _).1 hdq
  have himg : sphereIncl (q + 3) '' univ = discSphere (q + 3) := by
    rw [image_univ]
    exact Set.ext fun z => ⟨fun ⟨y, hy⟩ => hy ▸ mem_sphere_zero_iff_norm.1 y.2,
      fun hz => ⟨⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  have hind : IsInducing (sphereIncl (q + 3)) := by
    refine IsInducing.of_comp (sphereIncl (q + 3)).continuous continuous_subtype_val ?_
    exact IsInducing.subtypeVal
  rw [← himg, ← map_supportedIn ℤ (sphereIncl (q + 3)) (n := q + 2) hind] at hb
  obtain ⟨a', -, ha'⟩ := hb
  have hinj : Injective (push ℤ (sphereIncl (q + 3)) (q + 1)) := by
    rw [show push ℤ (sphereIncl (q + 3)) (q + 1) =
        Finsupp.lmapDomain ℤ ℤ (fun t => (sphereIncl (q + 3)).comp t) from
      hom_ext fun t => by rw [push_generator]; simp [generator]]
    refine Finsupp.mapDomain_injective fun a b h => ?_
    refine ContinuousMap.ext fun t => ?_
    have h' := DFunLike.congr_fun h t
    exact Subtype.ext (congrArg (fun z : Disc (q + 3) => z.1) h')
  have hda' : boundary ℤ (q + 1) a' = 0 := by
    refine hinj ?_
    rw [map_zero, push_boundary, ha']
    exact (singularComplex ℤ (Disc (q + 3))).d_sq _ d'
  have hcyc : (Submodule.Quotient.mk a' : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2) := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change boundary ℤ (q + 1) a' ∈ supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1)
    rw [hda']
    exact Submodule.zero_mem _
  obtain ⟨n, hn⟩ := hgen ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hcyc)
  have h1 : discClass (q + 3) (by omega) =
      n • (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a d hd) :=
    hdc.symm.trans (disc_class_smul ha hcyc hd ha'.symm n hn)
  set E := Classical.choice (nonempty_discHomologyEquiv (q + 3) (by omega)) with hE
  have hκ : E (discClass (q + 3) (by omega)) = 1 := E.apply_symm_apply 1
  set t := (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a d hd) with ht
  have h2 : n * E t = 1 := by
    rw [← smul_eq_mul, ← map_zsmul, ← h1, hκ]
  have hu : IsUnit (E t) := IsUnit.of_mul_eq_one_right n h2
  obtain ⟨ε, hε⟩ := hu
  refine ⟨ε, E.injective ?_⟩
  rw [map_zsmul, hκ, ← hε, smul_eq_mul, mul_one]

theorem Marking.exists_isCoreClass_of_coreMap [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (i : Fin α) (F : C(Disc (q + 3), PathCover x)) (hF : m.IsCoreMap i F) :
    ∃ ε : ℤˣ, m.IsCoreClass i ((ε : ℤ) • (Relative.inducedMap ℤ _ _ F
      (m.mapsTo_coreMap i F hF)).homologyMap (q + 3) (discClass (q + 3) (by omega))) := by
  obtain ⟨a, ha, haz, hgen⟩ := exists_orientedCycle (q := q) (m.orient i)
  obtain ⟨d, hd⟩ := exists_discFilling a ha
  obtain ⟨ε, hε⟩ := exists_discClass_eq ha hgen hd
  have hrel : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
      (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3) :=
    (Relative.inducedMap ℤ _ _ F (m.mapsTo_coreMap i F hF)).maps_cycles (cycle_disc a d hd)
  have e : (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ hrel =
      (ε : ℤ) • (Relative.inducedMap ℤ _ _ F
        (m.mapsTo_coreMap i F hF)).homologyMap (q + 3) (discClass (q + 3) (by omega)) := by
    refine ((Relative.inducedMap ℤ _ _ F
      (m.mapsTo_coreMap i F hF)).homologyMap_cycleClass (cycle_disc a d hd)).symm.trans ?_
    rw [hε, map_zsmul]
  exact ⟨ε, F, a, d, hF, ⟨ha, haz⟩, hd, hrel, e.symm⟩

theorem Marking.exists_isCoreClass [ConnectedSpace c.total] (m : Marking ξ q s α β x) (i : Fin α) :
    ∃ e, m.IsCoreClass i e := by
  obtain ⟨F, hF, -, -, -⟩ := m.exists_coreMap_full i
  obtain ⟨ε, h⟩ := m.exists_isCoreClass_of_coreMap i F hF
  exact ⟨_, h⟩

theorem Marking.isCoreClass_unique [ConnectedSpace c.total] (m : Marking ξ q s α β x) (i : Fin α)
    (hbelow : ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high i) → f z < m.value)
    {e e' : Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3)}
    (he : m.IsCoreClass i e) (he' : m.IsCoreClass i e') : e = e' := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  obtain ⟨F, a, d, hF, ha, hd, h, rfl⟩ := he
  obtain ⟨F', a', d', hF', ha', hd', h', rfl⟩ := he'
  obtain ⟨G, hbdy, hGl, hGi, hGs⟩ := m.exists_coreDisc i
  have hrange : ∀ F : C(Disc (q + 3), PathCover x), m.IsCoreMap i F →
      ∀ z, (F z).1 ∈ range G := fun F hF z => hGs hbelow _ (hF.2 z).1 (hF.2 z).2
  set emb := (G.continuous.isClosedEmbedding hGi).isEmbedding.toHomeomorph with hemb
  have hinv : ∀ F : C(Disc (q + 3), PathCover x), m.IsCoreMap i F →
      ∃ g : C(Disc (q + 3), Disc (q + 3)), (∀ z, G (g z) = (F z).1) ∧
        ∀ y, g (sphereIncl _ y) = sphereIncl _ y := by
    intro F hF
    refine ⟨⟨fun z => emb.symm ⟨(F z).1, hrange F hF z⟩, emb.symm.continuous.comp
      (((coverProj c x).continuous.comp F.continuous).subtype_mk _)⟩, fun z => ?_, fun y => ?_⟩
    · exact congrArg Subtype.val (emb.apply_symm_apply ⟨(F z).1, hrange F hF z⟩)
    · refine hGi ?_
      refine (congrArg Subtype.val (emb.apply_symm_apply
        ⟨(F (sphereIncl _ y)).1, hrange F hF _⟩)).trans ?_
      change (F (sphereIncl (q + 3) y)).1 = G (sphereIncl (q + 3) y)
      rw [hF.1 y (PathConnectedSpace.somePath m.spherePoint y), hbdy]
  obtain ⟨g, hg, hgs⟩ := hinv F hF
  obtain ⟨g', hg', hgs'⟩ := hinv F' hF'
  have hconv : ∀ (t : I) (z : Disc (q + 3)),
      (1 - (t : ℝ)) • (g z).1 + (t : ℝ) • (g' z).1 ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := fun t z =>
    convex_closedBall _ _ (g z).2 (g' z).2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  let H : C(I × Disc (q + 3), c.total) :=
    G.comp ⟨fun p => ⟨_, hconv p.1 p.2⟩, Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (g'.continuous.comp continuous_snd)))) _⟩
  have hH0 : ∀ z, H (0, z) = coverProj c x (F z) := fun z => by
    change G ⟨_, hconv 0 z⟩ = (F z).1
    rw [← hg]
    refine congrArg G (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • (g z).1 + ((0 : I) : ℝ) • (g' z).1 = (g z).1
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  have hH1 : ∀ z, H (1, z) = (F' z).1 := fun z => by
    change G ⟨_, hconv 1 z⟩ = (F' z).1
    rw [← hg']
    refine congrArg G (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) • (g z).1 + ((1 : I) : ℝ) • (g' z).1 = (g' z).1
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  have hHs : ∀ (t : I) y, H (t, sphereIncl _ y) = G (sphereIncl _ y) := fun t y => by
    refine congrArg G (Subtype.ext ?_)
    change (1 - (t : ℝ)) • (g (sphereIncl _ y)).1 + (t : ℝ) • (g' (sphereIncl _ y)).1 =
      (sphereIncl (q + 3) y).1
    rw [hgs, hgs', ← add_smul, sub_add_cancel, one_smul]
  set L := hcov.liftHomotopy H F hH0 with hL
  have hLp : ∀ p, (L p).1 = H p := fun p =>
    congrFun (hcov.liftHomotopy_lifts H F hH0) p
  have hL0 : ∀ z, L (0, z) = F z := fun z => hcov.liftHomotopy_zero H F hH0 z
  have hLs : ∀ (t : I) y, L (t, sphereIncl _ y) = F (sphereIncl _ y) := by
    intro t y
    have hc : Continuous fun t : I => L (t, sphereIncl (q + 3) y) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have key := hcov.eq_of_comp_eq hc
      (continuous_const (y := F (sphereIncl (q + 3) y))) (funext fun t => by
        change (L (t, sphereIncl _ y)).1 = (F (sphereIncl _ y)).1
        rw [hLp, hHs, hF.1 y (PathConnectedSpace.somePath m.spherePoint y), hbdy])
      0 (hL0 _)
    exact congrFun key t
  have hFF' : ∀ y, F (sphereIncl (q + 3) y) = F' (sphereIncl _ y) := fun y => by
    rw [hF.1 y (PathConnectedSpace.somePath m.spherePoint y),
      hF'.1 y (PathConnectedSpace.somePath m.spherePoint y)]
  have hL1 : ∀ z, L (1, z) = F' z := by
    have hc : Continuous fun z => L (1, z) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    have key := hcov.eq_of_comp_eq hc F'.continuous (funext fun z => by
      change (L (1, z)).1 = (F' z).1
      rw [hLp, hH1]) (sphereIncl (q + 3) m.spherePoint) ((hLs 1 _).trans (hFF' _))
    exact congrFun key
  let K : ContinuousMap.Homotopy F F' :=
    { toContinuousMap := L
      map_zero_left := hL0
      map_one_left := hL1 }
  have hsW : MapsTo F (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ m.value}) := by
    intro z hz
    have e : z = sphereIncl (q + 3) ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩ := rfl
    rw [e]
    change f (F (sphereIncl (q + 3) _)).1 ≤ m.value
    rw [hF.1 _ (PathConnectedSpace.somePath m.spherePoint _)]
    exact ((show m.level.incl _ ∈ f.toFun ⁻¹' {m.value} from m.level.range_eq ▸ mem_range_self _)).le
  have hsW' : MapsTo F' (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ m.value}) := by
    intro z hz
    have e : z = sphereIncl (q + 3) ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩ := rfl
    rw [e, ← hFF']
    exact hsW hz
  have hind := relative_eq_of_homotopy (A := discSphere (q + 3))
    (B := coverProj c x ⁻¹' {y | f y ≤ m.value}) K (fun t z hz => by
      have e : z = sphereIncl (q + 3) ⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩ := rfl
      change L (t, z) ∈ _
      rw [e, hLs]
      exact hsW hz) hsW hsW' (q + 3)
  have hmap : ∀ (F : C(Disc (q + 3), PathCover x))
      (hs : MapsTo F (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ m.value}))
      (d : Chains ℤ (Disc (q + 3)) (q + 3))
      (hz : (Submodule.Quotient.mk d : (Relative.complex ℤ (discSphere (q + 3))).M (q + 3)) ∈
        (Relative.complex ℤ (discSphere (q + 3))).cycles (q + 3))
      (hz' : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
        (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3)),
      (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ hz' =
        (Relative.inducedMap ℤ _ _ F hs).homologyMap (q + 3)
          ((Relative.complex ℤ (discSphere (q + 3))).cycleClass _ hz) := by
    intro F hs d hz hz'
    exact ((Relative.inducedMap ℤ _ _ F hs).homologyMap_cycleClass hz).symm
  rw [hmap F hsW d (cycle_disc a d hd) h, hmap F' hsW' d' (cycle_disc a' d' hd') h', ← hind]
  refine congrArg _ ?_
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨ha₁', ha₂'⟩ := ha'
  have hcl : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha₁' =
      (1 : ℤ) • (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha₁ := by
    rw [one_smul]
    exact (bijective_pointRestriction q m.spherePoint).1 ((ha₂' _).trans (ha₂ _).symm)
  exact ((disc_class_smul ha₁ ha₁' hd hd' 1 hcl).trans (one_smul ℤ _)).symm

end Novikov.SmoothCobordism.Slide
