module

public import Novikov.WallSurgery.Tori.CobordismOfEquivSmooth

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

theorem injective_mfderiv_of_within_leftInverse {E H E' H' E'' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    {f : A → B} {g : B → C} {D : A → C} {S : Set B} {a : A} (hfS : ∀ z, f z ∈ S)
    (hf : MDifferentiableAt I J f a) (hg : MDifferentiableWithinAt J K g S (f a))
    (h : (fun z => g (f z)) =ᶠ[𝓝 a] D)
    (hD : Injective (mfderiv I K D a)) : Injective (mfderiv I J f a) := by
  have h1 := hg.hasMFDerivWithinAt.comp a hf.hasMFDerivAt.hasMFDerivWithinAt
    (show (univ : Set A) ⊆ f ⁻¹' S from fun z _ => hfS z)
  have h2 := (hasMFDerivWithinAt_univ.1 h1).congr_of_eventuallyEq h.symm
  intro u v huv
  apply hD
  rw [h2.mfderiv]
  exact congrArg (mfderivWithin J K g S (f a)) huv

theorem injective_mfderiv_faceProduct_val (p : FaceProduct y) :
    Injective (mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
      (FaceProduct.val y) p) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {A : Type} [TopologicalSpace A] [ChartedSpace H A]
      (φ : A → FaceProduct y) (a : A),
      IsLocalDiffeomorphAt I (manifoldModel (k + 1 + n)) ∞ φ a →
      Injective (mfderiv I ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (fun z => FaceProduct.val y (φ z)) a) →
      Injective (mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (FaceProduct.val y) (φ a)) := by
    intro E H _ _ _ I A _ _ φ a hφ hi
    have h1 := mfderiv_comp a ((contMDiff_faceProduct_val y).mdifferentiableAt hne)
      (hφ.mdifferentiableAt hne)
    intro u v huv
    obtain ⟨u', hu'⟩ := (hφ.mfderivToContinuousLinearEquiv hne).surjective u
    obtain ⟨v', hv'⟩ := (hφ.mfderivToContinuousLinearEquiv hne).surjective v
    change mfderiv I (manifoldModel (k + 1 + n)) φ a u' = u at hu'
    change mfderiv I (manifoldModel (k + 1 + n)) φ a v' = v at hv'
    have h2 : u' = v' := by
      apply hi
      change mfderiv I ((manifoldModel (k + n)).prod 𝓘(ℝ)) (FaceProduct.val y ∘ φ) a u' =
        mfderiv I ((manifoldModel (k + n)).prod 𝓘(ℝ)) (FaceProduct.val y ∘ φ) a v'
      rw [h1]
      change mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (FaceProduct.val y) (φ a) (mfderiv I (manifoldModel (k + 1 + n)) φ a u') =
        mfderiv (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (FaceProduct.val y) (φ a) (mfderiv I (manifoldModel (k + 1 + n)) φ a v')
      rw [hu', hv']
      exact huv
    rw [← hu', ← hv', h2]
  have hcm := contMDiff_faceProduct_val y
  set S : Set (y.manifold × ℝ) := {z | z.2 ^ 2 ≤ faceHeight y z.1} with hS
  by_cases h : 0 < faceHeight y (p.val y).1
  · rw [← interiorEmbed_of y p h]
    set q : FaceInterior y := (ManifoldInterior.mk (p.val y).1
      (mem_interior_of_faceHeight_pos y h), projIcc 0 1 zero_le_one
        (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2)) with hq
    refine key _ q (isLocalDiffeomorph_interiorEmbed y q) ?_
    set f : FaceInterior y → y.manifold × ℝ := fun z => FaceProduct.val y (interiorEmbed y z)
      with hf
    set g : y.manifold × ℝ → y.manifold × unitInterval := fun z =>
      (z.1, projIcc 0 1 zero_le_one ((z.2 / Real.sqrt (faceHeight y z.1) + 1) / 2)) with hg
    set D : FaceInterior y → y.manifold × unitInterval := Prod.map ManifoldInterior.val id with hD
    have hfd : MDifferentiableAt ((closedModel (k + n)).prod (𝓡∂ 1))
        ((manifoldModel (k + n)).prod 𝓘(ℝ)) f q :=
      (hcm.mdifferentiableAt hne).comp q
        ((isLocalDiffeomorph_interiorEmbed y q).mdifferentiableAt hne)
    have hfq : (f q).1 = q.1.val := rfl
    have hpos : 0 < faceHeight y (f q).1 := faceHeight_pos_of_interior y q.1
    have hgd : MDifferentiableWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ))
        ((manifoldModel (k + n)).prod (𝓡∂ 1)) g S (f q) := by
      refine ContMDiffWithinAt.mdifferentiableWithinAt ?_ hne
      refine contMDiffWithinAt_fst.prodMk ?_
      set U : Set (y.manifold × ℝ) := {z | 0 < faceHeight y z.1} with hU
      have hUo : IsOpen U := isOpen_lt continuous_const
        ((continuous_faceHeight y).comp continuous_fst)
      have h1 : ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z => (z.2 / Real.sqrt (faceHeight y z.1) + 1) / 2) (S ∩ U) := by
        intro z hz
        have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (w.1 / Real.sqrt w.2 + 1) / 2)
            (z.2, faceHeight y z.1) :=
          ((contDiffAt_fst.div (ContDiffAt.comp (z.2, faceHeight y z.1) (g := Real.sqrt)
            (f := Prod.snd) (Real.contDiffAt_sqrt (ne_of_gt hz.2)) contDiffAt_snd)
            (Real.sqrt_pos.2 hz.2).ne').add contDiffAt_const).div_const 2
        have h3 : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
            (fun w : y.manifold × ℝ => (w.2, faceHeight y w.1)) z :=
          contMDiffAt_snd.prodMk_space
            ((contMDiff_faceHeight y).contMDiffAt.comp z contMDiffAt_fst)
        exact (ContMDiffAt.comp z (g := fun w : ℝ × ℝ => (w.1 / Real.sqrt w.2 + 1) / 2)
          h2.contMDiffAt h3).contMDiffWithinAt
      have h4 : ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ)) (𝓡∂ 1) ∞
          (fun z => projIcc (0 : ℝ) 1 zero_le_one
            ((z.2 / Real.sqrt (faceHeight y z.1) + 1) / 2)) (S ∩ U) :=
        contMDiffOn_projIcc.comp h1 fun z hz => unit_of_sq_le hz.2 hz.1
      have hfS : f q ∈ S := (interiorEmbed y q).sq_le y
      exact (h4 (f q) ⟨hfS, hpos⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin S (hUo.mem_nhds hpos))
    refine injective_mfderiv_of_within_leftInverse (S := S) (D := D) (g := g)
      (fun z => (interiorEmbed y z).sq_le y) hfd hgd ?_ ?_
    · refine Eventually.of_forall fun z => ?_
      have hz := faceHeight_pos_of_interior y z.1
      have hs : Real.sqrt (faceHeight y z.1.val) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
      refine Prod.ext rfl ?_
      change projIcc (0 : ℝ) 1 zero_le_one (((2 * (z.2 : ℝ) - 1) *
        Real.sqrt (faceHeight y z.1.val) / Real.sqrt (faceHeight y z.1.val) + 1) / 2) = z.2
      rw [mul_div_cancel_right₀ _ hs, show (2 * (z.2 : ℝ) - 1 + 1) / 2 = z.2 by ring,
        projIcc_val]
    · have h1 : IsLocalDiffeomorphAt ((closedModel (k + n)).prod (𝓡∂ 1))
          ((manifoldModel (k + n)).prod (𝓡∂ 1)) ∞ D q :=
        Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
          (ManifoldInterior.isLocalDiffeomorphAt_val q.1)
          (show IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (id : unitInterval → unitInterval) q.2 from
            (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph q.2)
      exact (h1.mfderivToContinuousLinearEquiv hne).injective
  · obtain ⟨a, rfl⟩ := exists_eq_faceEmbed_of_not_pos y p h
    refine key _ a (isLocalDiffeomorph_faceEmbed y a) ?_
    set b := faceArg a with hb
    have hl := y.collar.isLocalDiffeomorph b
    set inv := hl.localInverse with hinv
    set f : BandDomain k n → y.manifold × ℝ := fun z => FaceProduct.val y (faceEmbed y z) with hf
    set g : y.manifold × ℝ → HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval := fun z =>
      (faceSphere (inv z.1).1.1 z.2, (inv z.1).1.2.1,
        projIcc 0 1 zero_le_one (16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2))) with hg
    have hfd : MDifferentiableAt (collarModel (k + 1) n)
        ((manifoldModel (k + n)).prod 𝓘(ℝ)) f a :=
      (hcm.mdifferentiableAt hne).comp a
        ((isLocalDiffeomorph_faceEmbed y a).mdifferentiableAt hne)
    have hfa : (f a).1 = y.collar.toFun b := rfl
    have hia : inv (f a).1 = b := hl.localInverse_left_inv hl.localInverse_mem_target
    have hgd : MDifferentiableWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (collarModel (k + 1) n) g S (f a) := by
      refine ContMDiffWithinAt.mdifferentiableWithinAt ?_ hne
      have h1 : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (collarModel k n) ∞
          (fun z : y.manifold × ℝ => inv z.1) (f a) :=
        ContMDiffAt.comp (f a) (g := fun x => inv x) (f := Prod.fst)
          (hfa ▸ hl.contMDiffAt_localInverse :) contMDiffAt_fst
      have h0 : ContMDiff (collarModel k n) (collarModel k n) ∞
          (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
      have h2 : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : y.manifold × ℝ => z.2) (f a) := contMDiffAt_snd
      have hv : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
          (fun z : y.manifold × ℝ => ((inv z.1).1.1 : EuclideanSpace ℝ (Fin k))) (f a) :=
        ((contMDiff_coe_handleSphere k).comp (contMDiff_fst.comp h0)).contMDiffAt.comp (f a) h1
      have ht : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun z : y.manifold × ℝ => (inv z.1).1.2.1) (f a) :=
        (contMDiff_fst.comp (contMDiff_snd.comp h0)).contMDiffAt.comp (f a) h1
      have hs : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : y.manifold × ℝ => ((inv z.1).1.2.2 : ℝ)) (f a) :=
        (contMDiff_subtypeVal_Icc.comp
          (contMDiff_snd.comp (contMDiff_snd.comp h0))).contMDiffAt.comp (f a) h1
      have hu : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (𝓡 k) ∞
          (fun z : y.manifold × ℝ => faceSphere (inv z.1).1.1 z.2) (f a) := by
        have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        classical
        have h3 : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin k) × ℝ =>
            merPt w.1 w.2 0) := contDiff_iff_contDiffAt.2 fun w =>
          contDiffAt_merPt contDiffAt_fst contDiffAt_snd contDiffAt_const
        have h4 : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
            (fun z : y.manifold × ℝ => merPt
              ((inv z.1).1.1 : EuclideanSpace ℝ (Fin k)) z.2 0) (f a) :=
          h3.contMDiff.contMDiffAt.comp (f a) (hv.prodMk_space h2)
        let Ω : Opens (EuclideanSpace ℝ (Fin (k + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
        have hne0 : ∀ z : y.manifold × ℝ,
            merPt ((inv z.1).1.1 : EuclideanSpace ℝ (Fin k)) z.2 0 ∈ Ω := fun z => by
          change merPt _ _ 0 ≠ 0
          rw [← coe_faceSphere, ← norm_ne_zero_iff,
            mem_sphere_zero_iff_norm.1 (faceSphere _ _).2]
          exact one_ne_zero
        let y0 : Ω := ⟨_, hne0 (f a)⟩
        refine ((contMDiff_normalizeSphere (k := k)).contMDiffAt.comp (f a)
          (contMDiffAt_liftTo Ω y0 h4 (hne0 (f a)))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_)
        have e : (liftTo Ω y0 (fun z : y.manifold × ℝ => merPt
            ((inv z.1).1.1 : EuclideanSpace ℝ (Fin k)) z.2 0) z :
            EuclideanSpace ℝ (Fin (k + 1))) =
            merPt ((inv z.1).1.1 : EuclideanSpace ℝ (Fin k)) z.2 0 := by
          rw [liftTo, dite_eq_left (hne0 z)]
        refine Subtype.ext ?_
        change (faceSphere (inv z.1).1.1 z.2 : EuclideanSpace ℝ (Fin (k + 1))) =
          ‖(liftTo Ω y0 _ z : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
            (liftTo Ω y0 _ z : EuclideanSpace ℝ (Fin (k + 1)))
        rw [e, ← coe_faceSphere, mem_sphere_zero_iff_norm.1 (faceSphere _ _).2, inv_one, one_smul]
      set U : Set (y.manifold × ℝ) := {z | y.collar.toFun (inv z.1) = z.1 ∧
        ((inv z.1).1.2.2 : ℝ) < 1 / 2 ∧ 16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2) < 1} with hU
      have hbs : (((inv (f a).1).1.2.2 : unitInterval) : ℝ) = sig a ^ 2 + dep a / 16 := by
        rw [hia]
        rfl
      have hUn : U ∈ 𝓝 (f a) := by
        have h3 : ∀ᶠ z in 𝓝 (f a), y.collar.toFun (inv z.1) = z.1 := by
          have h4 := hl.localInverse_eventuallyEq_right
          rw [← hfa] at h4
          exact continuousAt_fst.eventually h4
        have h5 : ∀ᶠ z in 𝓝 (f a), ((inv z.1).1.2.2 : ℝ) < 1 / 2 := by
          refine hs.continuousAt.eventually (gt_mem_nhds ?_)
          change (((inv (f a).1).1.2.2 : unitInterval) : ℝ) < 1 / 2
          rw [hbs]
          have := sig_sq_add_lt a
          linarith
        have h6 : ∀ᶠ z in 𝓝 (f a), 16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2) < 1 := by
          have h7 : ContinuousAt (fun z : y.manifold × ℝ =>
              16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2)) (f a) :=
            continuousAt_const.mul (hs.continuousAt.sub (continuousAt_snd.pow 2))
          refine h7.eventually (gt_mem_nhds ?_)
          change 16 * ((((inv (f a).1).1.2.2 : unitInterval) : ℝ) - sig a ^ 2) < 1
          rw [hbs]
          have := dep_lt a
          linarith
        filter_upwards [h3, h5, h6] with z h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hmaps : ∀ z ∈ S ∩ U, 16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2) ∈ Icc (0 : ℝ) 1 := by
        intro z hz
        have h1 : faceDepth y z.1 = (inv z.1).1.2.2 := by
          conv_lhs => rw [← hz.2.1]
          exact faceDepth_collar y _
        have h2 : z.2 ^ 2 ≤ faceHeight y z.1 := hz.1
        rw [faceHeight, h1, faceWeight_of_le hz.2.2.1.le] at h2
        exact ⟨mul_nonneg (by norm_num) (sub_nonneg.2 h2), hz.2.2.2.le⟩
      have hsq : ContDiff ℝ ∞ (fun w : ℝ × ℝ => 16 * (w.1 - w.2 ^ 2)) :=
        contDiff_const.mul (contDiff_fst.sub (contDiff_snd.pow 2))
      have h8 : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun z : y.manifold × ℝ => 16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2)) (f a) :=
        hsq.contMDiff.contMDiffAt.comp (f a) (hs.prodMk_space h2)
      have h9 : ContMDiffWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ)) (𝓡∂ 1) ∞
          (fun z : y.manifold × ℝ => projIcc (0 : ℝ) 1 zero_le_one
            (16 * (((inv z.1).1.2.2 : ℝ) - z.2 ^ 2))) (S ∩ U) (f a) := by
        have hfS : f a ∈ S := (faceEmbed y a).sq_le y
        exact ContMDiffWithinAt.comp (f a) (g := projIcc (0 : ℝ) 1 zero_le_one)
          (t := Icc (0 : ℝ) 1) (contMDiffOn_projIcc _ (hmaps _ ⟨hfS, mem_of_mem_nhds hUn⟩))
          h8.contMDiffWithinAt hmaps
      exact hu.contMDiffWithinAt.prodMk (ht.contMDiffWithinAt.prodMk
        (h9.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin S hUn)))
    have hgd' : MDifferentiableWithinAt ((manifoldModel (k + n)).prod 𝓘(ℝ))
        (collarModel (k + 1) n) g S (f a) := hgd
    refine injective_mfderiv_of_within_leftInverse (S := S)
      (D := (Subtype.val : BandDomain k n → _)) (g := g) (fun z => (faceEmbed y z).sq_le y)
      hfd hgd' ?_ ?_
    · have h1 : ∀ᶠ z in 𝓝 a, inv (y.collar.toFun (faceArg z)) = faceArg z := by
        have h2 : ∀ᶠ w in 𝓝 b, inv (y.collar.toFun w) = w :=
          hl.localInverse_eventuallyEq_left
        exact contMDiff_faceArg.continuous.continuousAt.eventually h2
      filter_upwards [h1] with z hz
      change g (y.collar.toFun (faceArg z), sig z) = z.1
      have h3 : faceSphere (dirn z) (sig z) = z.1.1 :=
        congrArg (fun w : BandDomain k n => w.1.1) (bandPoint_eta z)
      have h4 : 16 * (sig z ^ 2 + dep z / 16 - sig z ^ 2) = dep z := by ring
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change faceSphere (inv (y.collar.toFun (faceArg z))).1.1 (sig z) = z.1.1
        rw [hz]
        exact h3
      · change (inv (y.collar.toFun (faceArg z))).1.2.1 = z.1.2.1
        rw [hz]
        rfl
      · change projIcc 0 1 zero_le_one (16 * (((inv (y.collar.toFun
          (faceArg z))).1.2.2 : ℝ) - sig z ^ 2)) = z.1.2.2
        rw [hz]
        change projIcc 0 1 zero_le_one (16 * (sig z ^ 2 + dep z / 16 - sig z ^ 2)) = z.1.2.2
        rw [h4]
        exact projIcc_val zero_le_one z.1.2.2
    · have h1 := isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n)
        (collarDomain (k + 1) n (equatorBand k)) a
      exact (h1.mfderivToContinuousLinearEquiv hne).injective

end Novikov.WallSurgery.Tori
