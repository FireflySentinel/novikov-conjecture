module

public import Novikov.TopologicalBordism.PlaneFramesContinuity
public import Novikov.TopologicalBordism.TautologicalOrientation
public import Novikov.TopologicalBordism.FiniteRetract
public import Novikov.TopologicalBordism.Collapse

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Matrix Function
open Novikov.PontryaginDef
open scoped Simplicial unitInterval

namespace Novikov

theorem frontier_half_eq_empty {Z : Type*} [TopologicalSpace Z] (f : Z → ℝ) (hf : Continuous f)
    (hfU : ∀ z, f z < 1 / 3 ∨ 2 / 3 < f z) : frontier (Set.ofPred fun z => f z < 1 / 2) = ∅ := by
  have e1 : (Set.ofPred fun z => f z < 1 / 2) = Set.ofPred fun z => f z ≤ 1 / 2 := by
    ext z
    refine ⟨fun h => le_of_lt (show f z < 1 / 2 from h), fun h => ?_⟩
    have h' : f z ≤ 1 / 2 := h
    change f z < 1 / 2
    rcases hfU z with hz | hz <;> linarith
  have hcl : IsClopen (Set.ofPred fun z => f z < 1 / 2) :=
    ⟨e1 ▸ isClosed_le hf continuous_const, isOpen_lt hf continuous_const⟩
  exact hcl.frontier_eq

variable {q e p : ℕ}

def framePlaneHomeomorph (B : Frame q e) (P : OrientedPlane q e)
    (hB : Quotient.mk (frameSetoid q e) B = P) :
    {v : EuclideanSpace ℝ (Fin q) // P.projection v = v} ≃ₜ RealFiber e where
  toFun v := tautologicalVector B v.1
  invFun w := ⟨frameMap B.1 (WithLp.toLp 2 w),
    (congrArg (fun Q => OrientedPlane.projection Q (frameMap B.1 (WithLp.toLp 2 w))) hB).symm.trans
      (projection_mk_frameMap B _)⟩
  left_inv v := by
    refine Subtype.ext ?_
    have h : frameProjection B.1 v.1 = v.1 :=
      (congrArg (fun Q => OrientedPlane.projection Q v.1) hB).trans v.2
    change frameMap B.1 (WithLp.toLp 2 (tautologicalVector B v.1)) = v.1
    have e1 : WithLp.toLp 2 (tautologicalVector B v.1) = frameMap B.1ᵀ v.1 := by
      unfold tautologicalVector
      rw [WithLp.toLp_ofLp]
    rw [e1]
    exact h
  right_inv w := tautologicalVector_frameMap B w
  continuous_toFun := continuous_tautologicalVector.comp
    (continuous_const.prodMk continuous_subtype_val)
  continuous_invFun := ((frameMap B.1).continuous.comp (PiLp.continuous_toLp 2 _)).subtype_mk _

variable (hq' : q = e + p)

theorem germDegree_frameCoordinate (B : Frame q e) (P : OrientedPlane q e)
    (hB : Quotient.mk (frameSetoid q e) B = P) (τ : RealFiber e → TautologicalTotal q e)
    (hτ : IsFiberFrame (tautologicalMicrobundle hq') P τ)
    (hpos : (tautologicalOrientation hq').Positive P τ) :
    IsEmbeddingGerm (fun v => tautologicalVector B (τ v).1.2) ∧
      germDegree (fun v => tautologicalVector B (τ v).1.2) = 1 := by
  have hP : P ∈ planeDomain B := hB ▸ mem_planeDomain_self B
  let S := planeSection hq' B P
  have hS : Quotient.mk (frameSetoid q e) S = P := mk_planeSection hq' B hP
  have h1 (v : RealFiber e) : (τ v).1.1 = P := hτ.projection v
  have hmem (v : RealFiber e) : P.projection (τ v).1.2 = (τ v).1.2 := by
    have h := (τ v).2
    rwa [h1] at h
  have hz : (τ 0).1.2 = 0 := by
    rw [hτ.zero]
    rfl
  have hinj : Function.Injective fun v => (τ v).1.2 := fun a b h =>
    hτ.injective (Subtype.ext (Prod.ext ((h1 a).trans (h1 b).symm) h))
  have hcont : Continuous fun v => (τ v).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp hτ.continuous)
  have hsub : Function.Injective fun v =>
      (⟨(τ v).1.2, hmem v⟩ : {v : EuclideanSpace ℝ (Fin q) // P.projection v = v}) :=
    fun a b h => hinj (congrArg Subtype.val h)
  have germOf (C : Frame q e) (hC : Quotient.mk (frameSetoid q e) C = P) :
      IsEmbeddingGerm (fun v => tautologicalVector C (τ v).1.2) := by
    refine IsEmbeddingGerm.of_injective
      ((framePlaneHomeomorph C P hC).continuous.comp (hcont.subtype_mk hmem))
      ((framePlaneHomeomorph C P hC).injective.comp hsub) ?_
    rw [hz, tautologicalVector_zero]
  have hχ : germDegree (fun v => tautologicalVector S (τ v).1.2) = 1 := by
    have hsec : (tautologicalMicrobundle hq').sectionMap P ∈ (tautologicalChart hq' B).source := hP
    have h := hpos B hsec
    have e1 : (fun v => ((tautologicalOrientation hq').chart B (τ v)).2) =
        fun v => tautologicalVector S (τ v).1.2 := by
      funext v
      change tautologicalVector (planeSection hq' B (τ v).1.1) (τ v).1.2 = _
      rw [h1]
    rwa [e1] at h
  have hch : IsEmbeddingGerm (fun w : RealFiber e =>
      tautologicalVector B (frameMap S.1 (WithLp.toLp 2 w))) := by
    let a := (framePlaneHomeomorph S P hS).symm.trans (framePlaneHomeomorph B P hB)
    refine IsEmbeddingGerm.of_injective a.continuous a.injective ?_
    change tautologicalVector B (frameMap S.1 (WithLp.toLp 2 0)) = 0
    rw [WithLp.toLp_zero, map_zero, tautologicalVector_zero]
  have hSB : S ≈ B := Quotient.exact (hS.trans hB.symm)
  have hcomp : (fun w : RealFiber e => tautologicalVector B (frameMap S.1 (WithLp.toLp 2 w))) ∘
      (fun v => tautologicalVector S (τ v).1.2) =
      fun v => tautologicalVector B (τ v).1.2 := by
    funext v
    have h := congrArg Subtype.val
      ((framePlaneHomeomorph S P hS).symm_apply_apply ⟨(τ v).1.2, hmem v⟩)
    exact congrArg (tautologicalVector B) h
  refine ⟨germOf B hB, ?_⟩
  have h := hch.degree_comp (germOf S hS)
  rw [hcomp, germDegree_frameChange hSB, hχ, one_mul] at h
  exact h

theorem fiberPositive_point (n : SimplexCategory)
    (x : (orientedBundleClassifyingSimplicialSet e).obj (op n)) (t : Delta n)
    (s1 : RealFiber e → RealFiber e) (hc : Continuous s1) (hi : Function.Injective s1)
    (h0 : s1 0 = 0) (hg : IsEmbeddingGerm s1) (hd : germDegree s1 = 1) :
    FiberPositive (realizationModelMk (orientedBundleClassifyingSimplicialSet e) n x t)
      (fun v => (orientedUniversalTwist e).point n x t (s1 v)) := by
  obtain ⟨c, hb, ho⟩ := exists_orientedChart
    (realizationModelMk (orientedBundleClassifyingSimplicialSet e) n x t)
  have hW : c.W n x t := hb
  have hz : IsZeroFrame (realizationModelMk (orientedBundleClassifyingSimplicialSet e) n x t)
      (fun v => (orientedUniversalTwist e).point n x t (s1 v)) := by
    refine ⟨((orientedUniversalTwist e).continuous_point n x).comp
      (continuous_const.prodMk hc), fun _ => rfl, ?_, fun a b h => hi ?_⟩
    · rw [h0]
      rfl
    · exact ((orientedUniversalTwist e).pointHomeomorph n x t).injective (Subtype.ext h)
  refine (fiberPositive_iff c ho hb hz).mpr ?_
  have e1 : (fun v => (c.coord ((orientedUniversalTwist e).point n x t (s1 v))).2) =
      (c.F n x t : RealFiber e → RealFiber e) ∘ s1 := by
    funext v
    rw [c.coord_point n x t _ hW]
    rfl
  have gF : IsEmbeddingGerm (c.F n x t : RealFiber e → RealFiber e) :=
    .of_injective (c.F n x t).continuous (c.F n x t).injective (c.F_zero n x t)
  rw [e1, gF.degree_comp hg, ho n x t hW, hd, one_mul]

variable (hq : q = p + e) (hp : 0 < p) (A : (planeBorel hq hp).Subcomplex)
  (gB : C(OrientedPlane q e, OrientedBase e))
  (h : TautologicalTotal q e ≃ₜ PullbackTotal (orientedUniversalTwist e).universalMicrobundle gB)

theorem homotopic_frameBaseMap [(A : SSet.{0}).Finite]
    (hproj : ∀ z, (h z).1.1 = z.1.1)
    (hsec : ∀ P, (h ((tautologicalMicrobundle hq').sectionMap P)).1 =
      (P, (orientedUniversalTwist e).universalMicrobundle.sectionMap (gB P)))
    (hpos : ∀ (P : OrientedPlane q e) (s : RealFiber e → TautologicalTotal q e),
      IsFiberFrame (tautologicalMicrobundle hq') P s →
      (tautologicalOrientation hq').Positive P s → FiberPositive (gB P) (fun v => (h (s v)).1.2)) :
    (frameBaseMap hq hp A).Homotopic (gB.comp (framePlaneMap hq hp A)) := by
  let B := RealizationModel (A : SSet.{0})
  let ξ := (orientedUniversalTwist e).universalMicrobundle
  let g1 : C(B × ℝ, OrientedPlane q e) := (framePlaneMap hq hp A).comp ContinuousMap.fst
  let η := (tautologicalMicrobundle hq').comap g1
  let O := (tautologicalOrientation hq').comap g1
  have hX : IsEuclideanNeighborhoodRetract (B × ℝ) :=
    isEuclideanNeighborhoodRetract_prod_line
      (isEuclideanNeighborhoodRetract_realizationModel (A : SSet.{0}))
  let C : Set (B × ℝ) := {x | x.2 ≤ 0 ∨ 1 ≤ x.2}
  let U : Set (B × ℝ) := {x | x.2 < 1 / 3 ∨ 2 / 3 < x.2}
  have hC : IsClosed C :=
    (isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd)
  have hU : IsOpen U :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hCU : C ⊆ U := by
    rintro x (hx | hx)
    · exact Or.inl (lt_of_le_of_lt hx (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) hx)
  let φ₀ : C(U, OrientedBase e) :=
    ⟨fun x => if x.1.2 < 1 / 2 then frameBaseMap hq hp A x.1.1
      else gB (framePlaneMap hq hp A x.1.1), by
      refine continuous_if (fun a ha => ?_) ?_ ?_
      · have h0 := frontier_half_eq_empty (fun x : U => x.1.2)
          (continuous_snd.comp continuous_subtype_val) (fun x => x.2)
        rw [h0] at ha
        exact ha.elim
      · exact ((frameBaseMap hq hp A).continuous.comp
          (continuous_fst.comp continuous_subtype_val)).continuousOn
      · exact (gB.continuous.comp ((framePlaneMap hq hp A).continuous.comp
          (continuous_fst.comp continuous_subtype_val))).continuousOn⟩
  let f1 : η.projection ⁻¹' U → (orientedUniversalTwist e).Total := fun z =>
    frameBundleMap hq hp A z.1.1.1.1 z.1.1.2.1.2
  let f2 : η.projection ⁻¹' U → (orientedUniversalTwist e).Total := fun z => (h z.1.1.2).1.2
  let F0 : η.projection ⁻¹' U → (orientedUniversalTwist e).Total := fun z =>
    if z.1.1.1.2 < 1 / 2 then f1 z else f2 z
  have hf1 : Continuous f1 := by
    have h1 : Continuous fun z : η.projection ⁻¹' U => z.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_frameBundleMap hq hp A).comp ((continuous_fst.comp
      (continuous_fst.comp h1)).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp h1))))
  have hf2 : Continuous f2 := by
    have h1 : Continuous fun z : η.projection ⁻¹' U => z.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact continuous_snd.comp (continuous_subtype_val.comp (h.continuous.comp h1))
  have hF0 : Continuous F0 := by
    refine continuous_if (fun a ha => ?_) hf1.continuousOn hf2.continuousOn
    have h0 := frontier_half_eq_empty (fun z : η.projection ⁻¹' U => z.1.1.1.2)
      (continuous_snd.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))) (fun z => z.2)
    rw [h0] at ha
    exact ha.elim
  have hprojF (z : η.projection ⁻¹' U) : ξ.projection (F0 z) = φ₀ ⟨η.projection z.1, z.2⟩ := by
    have hz : framePlaneMap hq hp A z.1.1.1.1 = z.1.1.2.1.1 := z.1.2
    change (orientedUniversalTwist e).projection (F0 z) =
      if z.1.1.1.2 < 1 / 2 then frameBaseMap hq hp A z.1.1.1.1
      else gB (framePlaneMap hq hp A z.1.1.1.1)
    unfold F0
    split
    · exact projection_frameBundleMap hq hp A _ _
    · have h2 := (h z.1.1.2).2
      rw [hproj, ← hz] at h2
      exact h2.symm
  have hsecF (x : U) : F0 ((η.restrict U).sectionMap x) = ξ.sectionMap (φ₀ x) := by
    change F0 _ = (orientedUniversalTwist e).zeroSection
      (if x.1.2 < 1 / 2 then frameBaseMap hq hp A x.1.1 else gB (framePlaneMap hq hp A x.1.1))
    change (if x.1.2 < 1 / 2 then frameBundleMap hq hp A x.1.1 0
      else (h ((tautologicalMicrobundle hq').sectionMap (framePlaneMap hq hp A x.1.1))).1.2) = _
    split
    · exact frameBundleMap_zero hq hp A _
    · rw [hsec]
      rfl
  have hfiber (x : U) : IsOpenEmbedding
      (fun z : {z : (univ : Set (η.projection ⁻¹' U)) // (η.restrict U).projection z.1 = x} =>
        (⟨F0 z.1.1, (hprojF z.1.1).trans (congrArg φ₀ z.2)⟩ :
          {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x})) := by
    let P := framePlaneMap hq hp A x.1.1
    let V := {v : EuclideanSpace ℝ (Fin q) // P.projection v = v}
    let pt : V → η.projection ⁻¹' U := fun v =>
      ⟨⟨(x.1, ⟨(P, v.1), v.2⟩), rfl⟩, x.2⟩
    have hpt : Continuous pt :=
      ((continuous_const.prodMk ((continuous_const.prodMk continuous_subtype_val).subtype_mk
        _)).subtype_mk _).subtype_mk _
    have hfst (z : {z : (univ : Set (η.projection ⁻¹' U)) //
        (η.restrict U).projection z.1 = x}) : z.1.1.1.1.1 = x.1 := congrArg Subtype.val z.2
    have hvm (z : {z : (univ : Set (η.projection ⁻¹' U)) //
        (η.restrict U).projection z.1 = x}) : P.projection z.1.1.1.1.2.1.2 = z.1.1.1.1.2.1.2 := by
      have h1 : framePlaneMap hq hp A z.1.1.1.1.1.1 = z.1.1.1.1.2.1.1 := z.1.1.1.2
      rw [hfst z] at h1
      have h2 := z.1.1.1.1.2.2
      rwa [← h1] at h2
    have hback (z : {z : (univ : Set (η.projection ⁻¹' U)) //
        (η.restrict U).projection z.1 = x}) : pt ⟨z.1.1.1.1.2.1.2, hvm z⟩ = z.1.1 := by
      have h1 : framePlaneMap hq hp A z.1.1.1.1.1.1 = z.1.1.1.1.2.1.1 := z.1.1.1.2
      rw [hfst z] at h1
      exact Subtype.ext (Subtype.ext (Prod.ext (hfst z).symm (Subtype.ext (Prod.ext h1 rfl))))
    let E : {z : (univ : Set (η.projection ⁻¹' U)) // (η.restrict U).projection z.1 = x} ≃ₜ V :=
      { toFun := fun z => ⟨z.1.1.1.1.2.1.2, hvm z⟩
        invFun := fun v => ⟨⟨pt v, mem_univ _⟩, Subtype.ext rfl⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (hback z))
        right_inv := fun _ => rfl
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_subtype_val)))))
        continuous_invFun := (hpt.subtype_mk _).subtype_mk _ }
    have key : ∃ G : V ≃ₜ {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x},
        ∀ v, (G v).1 = F0 (pt v) := by
      by_cases ht : x.1.2 < 1 / 2
      · obtain ⟨r, hr⟩ := Quot.mk_surjective x.1.1
        let n := r.1
        let a := r.2.1
        let t := r.2.2
        have hB : Quotient.mk (frameSetoid q e) (frameAtSimplex hq hp A n a t) = P :=
          congrArg (framePlaneMap hq hp A) hr
        have hb : φ₀ x = realizationModelMk (orientedBundleClassifyingSimplicialSet e) n
            ((frameClassifyingMap hq hp A).app (op n) a) t := by
          change (if x.1.2 < 1 / 2 then frameBaseMap hq hp A x.1.1
            else gB (framePlaneMap hq hp A x.1.1)) = _
          rw [ite_eq_left ht, ← hr]
          rfl
        let G := (framePlaneHomeomorph _ P hB).trans
          (((orientedUniversalTwist e).pointHomeomorph n
            ((frameClassifyingMap hq hp A).app (op n) a) t).trans
            (Homeomorph.setCongr (s := {z | (orientedUniversalTwist e).projection z =
              realizationModelMk (orientedBundleClassifyingSimplicialSet e) n
                ((frameClassifyingMap hq hp A).app (op n) a) t})
              (t := {w | ξ.projection w = φ₀ x}) (by rw [hb]; rfl)))
        refine ⟨G, fun v => ?_⟩
        change _ = if x.1.2 < 1 / 2 then frameBundleMap hq hp A x.1.1 v.1 else _
        rw [ite_eq_left ht, ← hr]
        rfl
      · have hb : φ₀ x = gB P := ite_eq_right ht
        have h1 (v : V) : ξ.projection (h ⟨(P, v.1), v.2⟩).1.2 = φ₀ x := by
          have h2 := (h ⟨(P, v.1), v.2⟩).2
          rw [hproj] at h2
          exact h2.symm.trans hb.symm
        have h2 (w : {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x}) :
            gB (P, w.1).1 = ξ.projection (P, w.1).2 := (w.2.trans hb).symm
        have h3 (w : {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x}) :
            (h.symm ⟨(P, w.1), h2 w⟩).1.1 = P := by
          have h4 := hproj (h.symm ⟨(P, w.1), h2 w⟩)
          rw [h.apply_symm_apply] at h4
          exact h4.symm
        have h5 (w : {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x}) :
            P.projection (h.symm ⟨(P, w.1), h2 w⟩).1.2 =
              (h.symm ⟨(P, w.1), h2 w⟩).1.2 := by
          have h4 := (h.symm ⟨(P, w.1), h2 w⟩).2
          rwa [h3] at h4
        have h6 (w : {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x}) :
            (⟨(P, (h.symm ⟨(P, w.1), h2 w⟩).1.2), h5 w⟩ : TautologicalTotal q e) =
              h.symm ⟨(P, w.1), h2 w⟩ :=
          Subtype.ext (Prod.ext (h3 w).symm rfl)
        let G : V ≃ₜ {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x} :=
          { toFun := fun v => ⟨(h ⟨(P, v.1), v.2⟩).1.2, h1 v⟩
            invFun := fun w => ⟨(h.symm ⟨(P, w.1), h2 w⟩).1.2, h5 w⟩
            left_inv := fun v => by
              refine Subtype.ext ?_
              have h4 : (⟨(P, (h ⟨(P, v.1), v.2⟩).1.2), h2 ⟨_, h1 v⟩⟩ :
                  PullbackTotal (orientedUniversalTwist e).universalMicrobundle gB) =
                  h ⟨(P, v.1), v.2⟩ :=
                Subtype.ext (Prod.ext (hproj ⟨(P, v.1), v.2⟩).symm rfl)
              change (h.symm ⟨(P, (h ⟨(P, v.1), v.2⟩).1.2), h2 ⟨_, h1 v⟩⟩).1.2 = v.1
              rw [h4, h.symm_apply_apply]
            right_inv := fun w => by
              refine Subtype.ext ?_
              change (h ⟨(P, (h.symm ⟨(P, w.1), h2 w⟩).1.2), h5 w⟩).1.2 = w.1
              rw [h6, h.apply_symm_apply]
            continuous_toFun := by
              refine Continuous.subtype_mk ?_ _
              exact continuous_snd.comp (continuous_subtype_val.comp (h.continuous.comp
                ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)))
            continuous_invFun := by
              refine Continuous.subtype_mk ?_ _
              exact continuous_snd.comp (continuous_subtype_val.comp (h.symm.continuous.comp
                ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))) }
        refine ⟨G, fun v => ?_⟩
        change _ = if x.1.2 < 1 / 2 then _ else (h ⟨(P, v.1), v.2⟩).1.2
        rw [ite_eq_right ht]
        rfl
    obtain ⟨G, hG⟩ := key
    have e1 : (fun z : {z : (univ : Set (η.projection ⁻¹' U)) //
        (η.restrict U).projection z.1 = x} =>
        (⟨F0 z.1.1, (hprojF z.1.1).trans (congrArg φ₀ z.2)⟩ :
          {w : (orientedUniversalTwist e).Total // ξ.projection w = φ₀ x})) = G ∘ E := by
      funext z
      refine Subtype.ext ?_
      change F0 z.1.1 = (G (E z)).1
      rw [hG]
      exact congrArg F0 (hback z).symm
    rw [e1]
    exact (E.trans G).isOpenEmbedding
  let f₀ : TopologicalMicrobundle.MicrobundleMap (η.restrict U) ξ φ₀ :=
    { domain := univ
      isOpen_domain := isOpen_univ
      section_mem := fun _ => mem_univ _
      toFun := F0
      continuousOn := hF0.continuousOn
      section_eq := hsecF
      projection_eq := fun z _ => hprojF z
      isOpenEmbedding_fiber := hfiber }
  have hf₀ : ∀ (x : U) (s : RealFiber e → η.projection ⁻¹' U), (∀ v, s v ∈ f₀.domain) →
      IsFiberFrame η x.1 (fun v => (s v).1) → O.Positive x.1 (fun v => (s v).1) →
        FiberPositive (φ₀ x) (f₀.toFun ∘ s) := by
    intro x s _ hs hO
    let P := framePlaneMap hq hp A x.1.1
    let τ : RealFiber e → TautologicalTotal q e := fun v => (s v).1.1.2
    have h1 (v : RealFiber e) : (s v).1.1.1 = x.1 := hs.projection v
    have hτp (v : RealFiber e) : (τ v).1.1 = P := by
      have h2 : framePlaneMap hq hp A (s v).1.1.1.1 = (τ v).1.1 := (s v).1.2
      rw [h1] at h2
      exact h2.symm
    have hτ : IsFiberFrame (tautologicalMicrobundle hq') P τ := by
      refine ⟨continuous_snd.comp (continuous_subtype_val.comp hs.continuous), hτp, ?_,
        fun a b hab => ?_⟩
      · exact congrArg (fun z => z.1.2) hs.zero
      · exact hs.injective (Subtype.ext (Prod.ext ((h1 a).trans (h1 b).symm) hab))
    have hτpos : (tautologicalOrientation hq').Positive P τ :=
      (tautologicalOrientation hq').positive_of_comap g1 x.1 (fun v => (s v).1) hO
    by_cases ht : x.1.2 < 1 / 2
    · obtain ⟨r, hr⟩ := Quot.mk_surjective x.1.1
      let n := r.1
      let a := r.2.1
      let t := r.2.2
      have hB : Quotient.mk (frameSetoid q e) (frameAtSimplex hq hp A n a t) = P :=
        congrArg (framePlaneMap hq hp A) hr
      obtain ⟨hg, hd⟩ := germDegree_frameCoordinate hq' _ P hB τ hτ hτpos
      have hz : (τ 0).1.2 = 0 := by
        rw [hτ.zero]
        rfl
      have hσc : Continuous fun v => tautologicalVector (frameAtSimplex hq hp A n a t) (τ v).1.2 :=
        continuous_tautologicalVector.comp (continuous_const.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp hτ.continuous)))
      have hσi : Function.Injective fun v =>
          tautologicalVector (frameAtSimplex hq hp A n a t) (τ v).1.2 := by
        intro b c hbc
        have hm (v : RealFiber e) : P.projection (τ v).1.2 = (τ v).1.2 := by
          have h := (τ v).2
          rwa [hτp] at h
        have h2 := (framePlaneHomeomorph _ P hB).injective
          (a₁ := ⟨(τ b).1.2, hm b⟩) (a₂ := ⟨(τ c).1.2, hm c⟩) hbc
        exact hτ.injective (Subtype.ext (Prod.ext ((hτp b).trans (hτp c).symm)
          (congrArg Subtype.val h2)))
      have h0 : tautologicalVector (frameAtSimplex hq hp A n a t) (τ 0).1.2 = 0 := by
        rw [hz, tautologicalVector_zero]
      have hfp := fiberPositive_point n ((frameClassifyingMap hq hp A).app (op n) a) t _ hσc hσi
        h0 hg hd
      have hb : φ₀ x = realizationModelMk (orientedBundleClassifyingSimplicialSet e) n
          ((frameClassifyingMap hq hp A).app (op n) a) t := by
        change (if x.1.2 < 1 / 2 then frameBaseMap hq hp A x.1.1
          else gB (framePlaneMap hq hp A x.1.1)) = _
        rw [ite_eq_left ht, ← hr]
        rfl
      have hf : f₀.toFun ∘ s = fun v => (orientedUniversalTwist e).point n
          ((frameClassifyingMap hq hp A).app (op n) a) t
          (tautologicalVector (frameAtSimplex hq hp A n a t) (τ v).1.2) := by
        funext v
        change (if (s v).1.1.1.2 < 1 / 2 then frameBundleMap hq hp A (s v).1.1.1.1 (τ v).1.2
          else _) = _
        rw [h1, ite_eq_left ht, ← hr]
        rfl
      rw [hb, hf]
      exact hfp
    · have hb : φ₀ x = gB P := ite_eq_right ht
      have hf : f₀.toFun ∘ s = fun v => (h (τ v)).1.2 := by
        funext v
        change (if (s v).1.1.1.2 < 1 / 2 then _ else (h (τ v)).1.2) = _
        rw [h1, ite_eq_right ht]
      rw [hb, hf]
      exact hpos P τ hτ hτpos
  obtain ⟨Φ, F, W, ⟨-, hCW, hW⟩, -⟩ := exists_classifyingMap_orientedUniversalTopologicalMicrobundle e
    η O hX C U hC hU hCU φ₀ f₀ hf₀
  have hΦ (x : B × ℝ) (hx : x ∈ C) : Φ x = φ₀ ⟨x, hCU hx⟩ := by
    obtain ⟨hmem, -, -, heq⟩ := hW _ (hCW (mem_image_of_mem _ hx))
    have h1 := F.section_eq x
    have h2 : f₀.toFun ((η.restrict U).sectionMap ⟨x, hCU hx⟩) = ξ.sectionMap (φ₀ ⟨x, hCU hx⟩) :=
      f₀.section_eq _
    have h3 : (⟨η.sectionMap x, hmem⟩ : η.projection ⁻¹' U) =
        (η.restrict U).sectionMap ⟨x, hCU hx⟩ := Subtype.ext rfl
    rw [heq, h3, h2] at h1
    have h4 := congrArg ξ.projection h1
    rw [ξ.projection_section, ξ.projection_section] at h4
    exact h4.symm
  refine ⟨{ toFun := fun z => Φ (z.2, (z.1 : ℝ))
            continuous_toFun := Φ.continuous.comp
              (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
            map_zero_left := fun b => ?_
            map_one_left := fun b => ?_ }⟩
  · have hx : (b, (0 : ℝ)) ∈ C := Or.inl le_rfl
    exact (hΦ _ hx).trans (ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2))
  · have hx : (b, (1 : ℝ)) ∈ C := Or.inr le_rfl
    exact (hΦ _ hx).trans (ite_eq_right (by norm_num : ¬(1 : ℝ) < 1 / 2))

end Novikov
