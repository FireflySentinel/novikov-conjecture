module

public import Novikov.SmoothStructure.Concordance.Face

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure

variable {n : ℕ}

def cornerFaces (n : ℕ) : Faces (Fin 2) (SlabSpace n) where
  coord := ![spaceCoord n, timeCoord n]
  axis := ![(Pi.single 0 1, 0), (0, EuclideanSpace.single 0 1)]
  self i := by
    fin_cases i
    · change (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 1) 0 = 1
      exact Pi.single_eq_same _ _
    · change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
      simp
  other i j h := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · rfl
    · rfl
    · exact absurd rfl h

theorem range_slabModel_eq_corner :
    range (slabModel n) = {v | ∀ i : Fin 2, 0 ≤ (cornerFaces n).coord i v} := by
  rw [range_slabModel]
  ext v
  refine ⟨fun h i => ?_, fun h => ⟨h 0, h 1⟩⟩
  fin_cases i
  · exact h.1
  · exact h.2

theorem exists_corner_nhds {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    (Θ : DiffStructure (slabModel n) X) (η : DiffStructure (slabModel n) N) (Φ : X → N)
    {W : Set X} (Wo : IsOpen W) {z : X} (zW : z ∈ W) (Φs : Θ.SmoothOn η Φ W)
    {e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (ze : z ∈ e.source)
    {d : OpenPartialHomeomorph N (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (hd : d ∈ η.atlas) (zd : Φ z ∈ d.source)
    (faces : ∀ p ∈ e.source, p ∈ W → Φ p ∈ d.source →
      (spaceCoord n (d.extend (slabModel n) (Φ p)) = 0 ↔
        spaceCoord n (e.extend (slabModel n) p) = 0) ∧
      (timeCoord n (d.extend (slabModel n) (Φ p)) = 0 ↔
        timeCoord n (e.extend (slabModel n) p) = 0))
    (inj : letI := Θ.chartedSpace; letI := η.chartedSpace
      Injective (mfderiv (slabModel n) (slabModel n) Φ z)) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧ Θ.SmoothOn η Φ V ∧ InjOn Φ V ∧
      (∀ O ⊆ V, IsOpen O → IsOpen (Φ '' O)) ∧
      ∀ q ∈ V, letI := Θ.chartedSpace; letI := η.chartedSpace
        Injective (mfderiv (slabModel n) (slabModel n) Φ q) := by
  classical
  let K := slabModel n
  have keys : (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas K ∞ X) ∧
      (let _ := η.chartedSpace; d ∈ IsManifold.maximalAtlas K ∞ N) := by
    refine ⟨?_, ?_⟩
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas he
    · let _ := η.chartedSpace
      have := η.isManifold
      exact IsManifold.subset_maximalAtlas hd
  have Φc : ContinuousOn Φ W := by
    let _ := Θ.chartedSpace
    let _ := η.chartedSpace
    exact ContMDiffOn.continuousOn (I := K) (I' := K) (n := ∞) Φs
  set v₀ := e.extend K z with hv₀
  set Ψ : SlabSpace n → SlabSpace n := fun v => d.extend K (Φ ((e.extend K).symm v)) with hΨ
  set N0 : Set X := e.source ∩ (W ∩ Φ ⁻¹' d.source) with hN
  have No : IsOpen N0 := e.open_source.inter (Φc.isOpen_inter_preimage Wo d.open_source)
  have zN : z ∈ N0 := ⟨ze, zW, zd⟩
  have v0r : v₀ ∈ range K := mem_range_self _
  have vz : (e.extend K).symm v₀ = z := e.extend_left_inv ze
  have pre : (e.extend K).target ∩ (e.extend K).symm ⁻¹' N0 ∈ 𝓝[range K] v₀ := by
    refine inter_mem (e.extend_target_mem_nhdsWithin ze) ?_
    exact mem_nhdsWithin_of_mem_nhds (e.extend_preimage_mem_nhds (I := K) ze (No.mem_nhds zN))
  obtain ⟨r0, r00, sub0⟩ := Metric.mem_nhdsWithin_iff.1 pre
  set B0 : Set (SlabSpace n) := ball v₀ r0 ∩ range K with hB0
  have B0c : Convex ℝ B0 := (convex_ball _ _).inter convex_range_slabModel
  have B0u : UniqueDiffOn ℝ B0 := by
    have := K.uniqueDiffOn.inter (isOpen_ball (x := v₀) (ε := r0))
    rwa [inter_comm] at this
  have v0B : v₀ ∈ B0 := ⟨mem_ball_self r00, v0r⟩
  have data : ∀ v ∈ B0, v ∈ (e.extend K).target ∧ (e.extend K).symm v ∈ N0 ∧
      e.extend K ((e.extend K).symm v) = v := by
    intro v hv
    have m := sub0 hv
    exact ⟨m.1, m.2, (e.extend K).right_inv m.1⟩
  have Ψs : ContDiffOn ℝ ∞ Ψ B0 := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    let _ := η.chartedSpace
    have := η.isManifold
    refine contMDiffOn_iff_contDiffOn.1 ?_
    have a : ContMDiffOn 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm B0 := by
      refine (contMDiffOn_extend_symm keys.1).mono fun v hv => ?_
      have m := (data v hv).1
      rwa [e.extend_target'] at m
    have b : ContMDiffOn K K ∞ Φ N0 := by
      have k : ContMDiffOn K K ∞ Φ W := Φs
      exact k.mono fun p hp => hp.2.1
    have c : ContMDiffOn K 𝓘(ℝ, SlabSpace n) ∞ (d.extend K) d.source :=
      (K.contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas keys.2)
    exact c.comp (b.comp a fun v hv => (data v hv).2.1) fun v hv => (data v hv).2.1.2.2
  have faces' : ∀ v ∈ B0, ∀ i : Fin 2, 0 ≤ (cornerFaces n).coord i (Ψ v) ∧
      ((cornerFaces n).coord i (Ψ v) = 0 ↔ (cornerFaces n).coord i v = 0) := by
    intro v hv i
    have dv := data v hv
    have m : Ψ v ∈ range K := mem_range_self _
    rw [range_slabModel_eq_corner] at m
    have f := faces _ dv.2.1.1 dv.2.1.2.1 dv.2.1.2.2
    rw [dv.2.2] at f
    refine ⟨m i, ?_⟩
    fin_cases i
    · exact f.1
    · exact f.2
  set D := fderivWithin ℝ Ψ B0 v₀ with hD
  have B0n : B0 ∈ 𝓝[range K] v₀ := by
    rw [hB0, inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r00)
  have Dd : HasFDerivWithinAt Ψ D (range K) v₀ :=
    (((Ψs v₀ v0B).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin B0n
  have Dinj : Injective D := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    let _ := η.chartedSpace
    have := η.isManifold
    have ee : e.MDifferentiable K K :=
      ⟨(contMDiffOn_of_mem_maximalAtlas keys.1).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas keys.1).mdifferentiableOn (by simp)⟩
    have dd : d.MDifferentiable K K :=
      ⟨(contMDiffOn_of_mem_maximalAtlas keys.2).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas keys.2).mdifferentiableOn (by simp)⟩
    have Φd : MDifferentiableAt K K Φ z := by
      have k : ContMDiffOn K K ∞ Φ W := Φs
      exact (k.contMDiffAt (Wo.mem_nhds zW)).mdifferentiableAt (by simp)
    have h1 : HasMFDerivAt K 𝓘(ℝ, SlabSpace n) (d.extend K) (Φ z)
        ((ContinuousLinearMap.id ℝ (SlabSpace n)).comp (mfderiv K K d (Φ z))) :=
      (mfderiv_model K (d (Φ z))).comp (Φ z) (dd.mdifferentiableAt zd).hasMFDerivAt
    have h2 := h1.comp z Φd.hasMFDerivAt
    have h3 : HasMFDerivAt K 𝓘(ℝ, SlabSpace n) (e.extend K) z
        ((ContinuousLinearMap.id ℝ (SlabSpace n)).comp (mfderiv K K e z)) :=
      (mfderiv_model K (e z)).comp z (ee.mdifferentiableAt ze).hasMFDerivAt
    have h4 : HasMFDerivWithinAt 𝓘(ℝ, SlabSpace n) 𝓘(ℝ, SlabSpace n) Ψ (range K)
        (e.extend K z) D := Dd.hasMFDerivWithinAt
    have h5 := HasMFDerivWithinAt.comp (s := univ) z h4 h3.hasMFDerivWithinAt
      (fun _ _ => mem_range_self _)
    have eq : (d.extend K ∘ Φ) =ᶠ[𝓝 z] (Ψ ∘ e.extend K) := by
      filter_upwards [e.open_source.mem_nhds ze] with q hq
      have l : (e.extend K).symm (e.extend K q) = q := e.extend_left_inv hq
      exact (congrArg (d.extend K ∘ Φ) l).symm
    have u := h2.mfderiv.symm.trans (eq.mfderiv_eq.trans (hasMFDerivWithinAt_univ.1 h5).mfderiv)
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨a, ha⟩ := ee.mfderiv_surjective ze w
    have q := congrArg (fun L => L a) u
    change mfderiv K K d (Φ z) (mfderiv K K Φ z a) = D (mfderiv K K e z a) at q
    rw [ha, hw] at q
    have b : mfderiv K K Φ z a = 0 :=
      dd.mfderiv_injective zd (q.trans (map_zero (mfderiv K K d (Φ z))).symm)
    have c : a = 0 := inj (b.trans (map_zero (mfderiv K K Φ z)).symm)
    rw [← ha, c, map_zero]
    rfl
  obtain ⟨r1, r10, inj1⟩ := exists_injOn_of_fderivWithin B0c B0u Ψs v0B Dinj
  have Dopen : ∀ᶠ v in 𝓝[B0] v₀, Injective (fderivWithin ℝ Ψ B0 v) := by
    have cd : ContinuousOn (fderivWithin ℝ Ψ B0) B0 := Ψs.continuousOn_fderivWithin B0u (by simp)
    exact (cd v₀ v0B).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds Dinj)
  obtain ⟨r2, r20, inj2⟩ := Metric.mem_nhdsWithin_iff.1 Dopen
  set ρ := min r0 (min r1 r2) with hρ
  have ρ0 : 0 < ρ := lt_min r00 (lt_min r10 r20)
  have B1 : ∀ v ∈ ball v₀ ρ ∩ range K, v ∈ B0 := fun v hv =>
    ⟨ball_subset_ball (min_le_left _ _) hv.1, hv.2⟩
  set V : Set X := N0 ∩ (e.extend K) ⁻¹' ball v₀ ρ with hV
  have ec : ContinuousOn (e.extend K) e.source := by
    have := e.continuousOn_extend (I := K)
    rwa [e.extend_source] at this
  have Vo : IsOpen V := by
    have k : ContinuousOn (e.extend K) N0 := ec.mono inter_subset_left
    exact k.isOpen_inter_preimage No isOpen_ball
  have zV : z ∈ V := ⟨zN, mem_ball_self ρ0⟩
  have vdata : ∀ q ∈ V, e.extend K q ∈ ball v₀ ρ ∩ range K ∧
      (e.extend K).symm (e.extend K q) = q ∧ Ψ (e.extend K q) = d.extend K (Φ q) := by
    intro q hq
    have l : (e.extend K).symm (e.extend K q) = q := e.extend_left_inv hq.1.1
    exact ⟨⟨hq.2, mem_range_self _⟩, l, congrArg (d.extend K ∘ Φ) l⟩
  have Vs : Θ.SmoothOn η Φ V := Φs.restrictSet fun q hq => hq.1.2.1
  refine ⟨V, Vo, zV, fun q hq => hq.1.2.1, Vs, ?_, ?_, ?_⟩
  · intro a ha b hb eq
    have va := vdata a ha
    have vb := vdata b hb
    have m : ∀ v ∈ ball v₀ ρ ∩ range K, v ∈ ball v₀ r1 ∩ B0 := fun v hv =>
      ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv.1, B1 v hv⟩
    have q := inj1 (m _ va.1) (m _ vb.1) (by rw [va.2.2, vb.2.2, eq])
    rw [← va.2.1, ← vb.2.1, q]
  · intro O' sub Oo
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have qV := sub hq
    have vq := vdata q qV
    set v := e.extend K q with hv
    have img : e.extend K '' O' ∈ 𝓝[range K] v := by
      rw [← e.map_extend_nhds (I := K) qV.1.1]
      exact image_mem_map (Oo.mem_nhds hq)
    obtain ⟨s, s0, ssub⟩ := Metric.mem_nhdsWithin_iff.1 img
    set A := cornerFaces n with hA
    set S : Finset (Fin 2) := Finset.univ.filter fun i => A.coord i v = 0 with hS
    set O2 : Set (SlabSpace n) := ball v s ∩ ball v₀ ρ ∩
      ⋂ i : Fin 2, {u | A.coord i v = 0 ∨ 0 < A.coord i u} with hO2
    have O2o : IsOpen O2 := by
      refine (isOpen_ball.inter isOpen_ball).inter (isOpen_iInter_of_finite fun i => ?_)
      by_cases h : A.coord i v = 0
      · have e' : {u : SlabSpace n | A.coord i v = 0 ∨ 0 < A.coord i u} = univ :=
          eq_univ_of_forall fun u => Or.inl h
        rw [e']
        exact isOpen_univ
      · have e' : {u : SlabSpace n | A.coord i v = 0 ∨ 0 < A.coord i u}
            = {u | 0 < A.coord i u} := by
          ext u
          exact ⟨fun k => k.resolve_left h, fun k => Or.inr k⟩
        rw [e']
        exact isOpen_lt continuous_const (A.coord i).continuous
    have vs : ∀ i, 0 ≤ A.coord i v := by
      have m := vq.1.2
      change v ∈ range (slabModel n) at m
      rw [range_slabModel_eq_corner] at m
      exact m
    have vO : v ∈ O2 := by
      refine ⟨⟨mem_ball_self s0, vq.1.1⟩, mem_iInter.2 fun i => ?_⟩
      rcases (vs i).lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h.symm
    have sub2 : ∀ u ∈ O2 ∩ A.corner S, u ∈ ball v₀ ρ ∩ range K ∧ u ∈ ball v s := by
      intro u hu
      refine ⟨⟨hu.1.1.2, ?_⟩, hu.1.1.1⟩
      change u ∈ range (slabModel n)
      rw [range_slabModel_eq_corner]
      intro i
      by_cases h : A.coord i v = 0
      · exact hu.2 i (by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
      · exact le_of_lt ((mem_iInter.1 hu.1.2 i).resolve_left h)
    have O2B : ∀ u ∈ O2 ∩ A.corner S, u ∈ B0 := fun u hu => B1 u (sub2 u hu).1
    have key := Faces.image_mem_nhdsWithin A A rfl S Ψ O2o vO
      (fun i hi => (Finset.mem_filter.1 hi).2) (Ψs.continuousOn.mono O2B)
      (fun a ha b hb eq => by
        have m : ∀ u ∈ O2 ∩ A.corner S, u ∈ ball v₀ r1 ∩ B0 := fun u hu =>
          ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (sub2 u hu).1.1, O2B u hu⟩
        exact inj1 (m a ha) (m b hb) eq)
      (fun u hu i _ => faces' u (O2B u hu) i)
    have le : range K ⊆ A.corner S := by
      intro u hu i _
      change u ∈ range (slabModel n) at hu
      rw [range_slabModel_eq_corner] at hu
      exact hu i
    have key' : Ψ '' (O2 ∩ A.corner S) ∈ 𝓝[range K] (Ψ v) := nhdsWithin_mono _ le key
    have dz : Φ q ∈ d.source := qV.1.2.2
    have Ψv : Ψ v = d.extend K (Φ q) := vq.2.2
    rw [← d.map_extend_symm_nhdsWithin_range (I := K) dz]
    refine mem_map.2 (mem_of_superset (?_ : Ψ '' (O2 ∩ A.corner S) ∈ 𝓝[range K]
      (d.extend K (Φ q))) ?_)
    · rwa [← Ψv]
    rintro _ ⟨u, hu, rfl⟩
    have m := sub2 u hu
    obtain ⟨q', hq', eq'⟩ := ssub ⟨m.2, m.1.2⟩
    have q'V := sub hq'
    have k := (vdata q' q'V).2.2
    rw [eq'] at k
    refine ⟨q', hq', ?_⟩
    rw [k, d.extend_left_inv q'V.1.2.2]
  · intro q hq
    have vq := vdata q hq
    set v := e.extend K q with hv
    have vB := B1 v vq.1
    have inj' : Injective (fderivWithin ℝ Ψ B0 v) :=
      inj2 ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) vq.1.1, vB⟩
    have vn : B0 ∈ 𝓝[range K] v := by
      have b : ball v₀ r0 ∈ 𝓝 v :=
        isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) vq.1.1)
      rw [hB0, inter_comm]
      exact inter_mem_nhdsWithin _ b
    have dv : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ B0 v) (range K) v :=
      (((Ψs v vB).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin vn
    have eq : (d.extend K ∘ Φ) =ᶠ[𝓝 q] (Ψ ∘ e.extend K) := by
      filter_upwards [Vo.mem_nhds hq] with w hw
      exact (vdata w hw).2.2.symm
    exact injective_mfderiv_of_charts Θ η Φ he hd hq.1.1 hq.1.2.2 Wo Φs hq.1.2.1
      Ψ dv inj' eq

end Novikov.Concordance
