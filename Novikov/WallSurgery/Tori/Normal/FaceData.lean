module

public import Novikov.WallSurgery.Tori.Normal.LevelSet
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real

namespace Novikov.WallSurgery.Tori

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} {H : ContinuousMap.Homotopy e.collapse e'.collapse}

theorem nonempty_structureRep (y : StructureRep k n) : Nonempty y.manifold := by
  obtain ⟨h, -⟩ := y.isHomotopyEquiv
  exact ⟨h.invFun (⟨0, mem_closedBall_self zero_le_one⟩, 0)⟩

theorem exists_collarPoint_eq_of_le (v : Disc k) (t : Torus n) (hv : 3 / 4 ≤ ‖v.1‖) :
    ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 ∧ collarPoint a.1 = (v, t) := by
  have hv0 : v.1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  have hs : ∀ i, ∃ s : ℝ, (s : AddCircle (1 : ℝ)) = t i := fun i =>
    QuotientAddGroup.mk_surjective (t i)
  choose s hs using hs
  have hI : 2 * (1 - ‖v.1‖) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : 2 * (1 - ‖v.1‖) < 1 := by linarith
  refine ⟨⟨(spherePoint v.1 hv0, s, ⟨2 * (1 - ‖v.1‖), hI⟩), trivial, h1⟩, ?_,
    Prod.ext (Subtype.ext ?_) (funext hs)⟩
  · change 2 * (1 - ‖v.1‖) ≤ 1 / 2
    linarith
  · change (1 - 2 * (1 - ‖v.1‖) / 2) • (‖v.1‖⁻¹ • v.1) = v.1
    have e₁ : 1 - 2 * (1 - ‖v.1‖) / 2 = ‖v.1‖ := by ring
    rw [e₁, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]

theorem eq_zero_of_inverse_twistOp {x : EuclideanSpace ℝ (Fin k)} {w : Fibre K}
    (h : Ring.inverse (twistOp γ x) w = 0) : w = 0 := by
  obtain ⟨c, hc⟩ := isUnit_twistOp γ x
  rw [← hc, Ring.inverse_unit] at h
  have h₁ : ((c : Fibre K →L[ℝ] Fibre K) * ((c⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) :
      Fibre K →L[ℝ] Fibre K)) w = 0 :=
    (congrArg (c : Fibre K →L[ℝ] Fibre K) h).trans (map_zero _)
  rwa [Units.mul_inv] at h₁

theorem hemiBall_neg_one_eq {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1) :
    hemiBall (-1) v = hemiBall 1 v := by
  have h : hemiCos (‖v‖ ^ 2) = 0 := by rw [hv, hemiCos_sq, mul_one, cos_pi_div_two]
  refine eq_of_initCoords_eq (by rw [initCoords_hemiBall, initCoords_hemiBall]) ?_
  rw [hemiBall_last, hemiBall_last, h, mul_zero, mul_zero]

theorem norm_eq_one_of_hemiCos {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1)
    (h : hemiCos (‖v‖ ^ 2) = 0) : ‖v‖ = 1 := by
  refine le_antisymm hv (not_lt.1 fun hlt => ?_)
  rw [hemiCos_sq] at h
  refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h
  · nlinarith [pi_pos, norm_nonneg v]
  · nlinarith [pi_pos]

theorem three_quarters_lt_norm_of_hemiCos {v : EuclideanSpace ℝ (Fin k)}
    (h : hemiCos (‖v‖ ^ 2) < sin (π / 8)) : 3 / 4 < ‖v‖ := by
  refine not_le.1 fun hle => not_le.2 h ?_
  rw [hemiCos_sq, ← cos_pi_div_two_sub]
  refine cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
  · nlinarith [pi_pos, norm_nonneg v]
  · linarith [pi_pos]
  · nlinarith [pi_pos]

namespace LevelFunction

variable (Φ : LevelFunction H)

def torusPoint (x : Φ.Total) : Torus n := fun i => torusOf ((Φ.point x).1 i)

def discPoint (x : Φ.Total) : Disc k :=
  ⟨discArcsin (initCoords (‖(Φ.point x).2.1‖⁻¹ • (Φ.point x).2.1)),
    mem_closedBall_zero_iff.2 (norm_discArcsin_le _)⟩

def faceSet (s : ℝ) : Set Φ.Total :=
  {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖ ∧ 0 ≤ s * (Φ.point x).2.1 (Fin.last k)}

def facePre (x : Φ.Total) : Target k n × Fibre K :=
  ((Φ.discPoint x, Φ.torusPoint x), (Φ.point x).2.2)

theorem continuous_ball : Continuous fun x : Φ.Total => (Φ.point x).2.1 :=
  continuous_fst.comp (continuous_snd.comp Φ.continuous_point)

theorem circle_ne_zero (x : Φ.Total) (i : Fin n) : (Φ.point x).1 i ≠ 0 :=
  (Φ.point_mem x).1 i

theorem continuous_torusPoint : Continuous Φ.torusPoint :=
  continuous_pi fun i => continuousOn_torusOf.comp_continuous
    ((continuous_apply i).comp (continuous_fst.comp Φ.continuous_point))
    fun x => Φ.circle_ne_zero x i

theorem isClosed_faceSet (s : ℝ) : IsClosed (Φ.faceSet s) :=
  (isClosed_le continuous_const Φ.continuous_ball.norm).inter (isClosed_le continuous_const
    (continuous_const.mul ((PiLp.continuous_apply 2 _ (Fin.last k)).comp Φ.continuous_ball)))

theorem continuousOn_facePre : ContinuousOn Φ.facePre {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖} := by
  have h0 : ∀ x ∈ {x : Φ.Total | 1 / 2 ≤ ‖(Φ.point x).2.1‖}, ‖(Φ.point x).2.1‖ ≠ 0 :=
    fun x (hx : 1 / 2 ≤ ‖(Φ.point x).2.1‖) => (lt_of_lt_of_le (by norm_num) hx).ne'
  have hu : ContinuousOn (fun x : Φ.Total => ‖(Φ.point x).2.1‖⁻¹ • (Φ.point x).2.1)
      {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖} :=
    (Φ.continuous_ball.norm.continuousOn.inv₀ h0).smul Φ.continuous_ball.continuousOn
  have hd : ContinuousOn Φ.discPoint {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖} :=
    IsInducing.subtypeVal.continuousOn_iff.2
      (continuous_discArcsin.comp_continuousOn (initCoords.continuous.comp_continuousOn hu))
  exact (hd.prodMk Φ.continuous_torusPoint.continuousOn).prodMk
    (continuous_snd.comp (continuous_snd.comp Φ.continuous_point)).continuousOn

theorem ball_eq_face {s : ℝ} (hs : s ^ 2 = 1) {x : Φ.Total} (hx : x ∈ Φ.faceSet s) :
    (Φ.point x).2.1 = ‖(Φ.point x).2.1‖ • hemiBall s (Φ.discPoint x).1 := by
  set b := (Φ.point x).2.1 with hb
  have h0 : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hx.1
  have hu : ‖‖b‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have h₁ : 0 ≤ s * (‖b‖⁻¹ • b) (Fin.last k) := by
    change 0 ≤ s * (‖b‖⁻¹ * b (Fin.last k))
    rw [mul_left_comm]
    exact mul_nonneg (inv_nonneg.2 h0.le) hx.2
  change b = ‖b‖ • hemiBall s (discArcsin (initCoords (‖b‖⁻¹ • b)))
  rw [← eq_hemiBall hs hu h₁, smul_inv_smul₀ h0.ne']

section Face

variable {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ} (hs : s ^ 2 = 1)
  (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
    p.2.1 = r • hemiBall s v.1 →
      levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))

include hs hf

theorem collapseFun_facePre {x : Φ.Total} (hx : x ∈ Φ.faceSet s) :
    f.collapseFun ((Φ.facePre x).1, ((Φ.facePre x).2 : FibreSphere K)) =
      ((0 : Fibre K) : FibreSphere K) := by
  rw [← Φ.levelFun_point hx.1]
  exact (hf _ (le_trans (by norm_num) hx.1) (Φ.discPoint x) (Φ.point x)
    (Φ.ball_eq_face hs hx)).symm

theorem facePre_mem {x : Φ.Total} (hx : x ∈ Φ.faceSet s) :
    Φ.facePre x ∈ range fun q => f.toFun (q, 0) := by
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := (f.collapseFun_eq_coe_iff _ _ _).1 (Φ.collapseFun_facePre f hs hf hx)
  refine ⟨q.1, ?_⟩
  change f.toFun (q.1, 0) = _
  rw [← hq₁]
  exact Prod.ext hq₂ (OnePoint.coe_injective hq₃)

omit hs hf

def faceQ (x : Φ.Total) : y₁.manifold :=
  haveI := nonempty_structureRep y₁
  invFun (fun q => f.toFun (q, 0)) (Φ.facePre x)

include hs hf

theorem apply_faceQ {x : Φ.Total} (hx : x ∈ Φ.faceSet s) :
    f.toFun (Φ.faceQ f x, 0) = Φ.facePre x :=
  haveI := nonempty_structureRep y₁
  invFun_eq (Φ.facePre_mem f hs hf hx)

theorem continuousOn_faceQ : ContinuousOn (Φ.faceQ f) (Φ.faceSet s) := by
  have hc : Continuous fun q => f.toFun (q, 0) :=
    f.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Injective fun q => f.toFun (q, 0) := fun a b h =>
    congrArg Prod.fst (f.isOpenEmbedding.injective h)
  refine (hc.isClosedEmbedding hi).isEmbedding.isInducing.continuousOn_iff.2 ?_
  exact (Φ.continuousOn_facePre.mono fun x hx => hx.1).congr fun x hx =>
    Φ.apply_faceQ f hs hf hx

theorem faceQ_collar {x : Φ.Total} (hx : x ∈ Φ.faceSet s)
    (hv : 3 / 4 ≤ ‖(Φ.discPoint x).1‖) :
    (Φ.point x).2.2 = 0 ∧ ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 ∧
      collarPoint a.1 = (Φ.facePre x).1 ∧ Φ.faceQ f x = y₁.collar.toFun a := by
  have hw : (Φ.point x).2.2 = 0 := by
    have h := Φ.collapseFun_facePre f hs hf hx
    change f.collapseFun ((Φ.discPoint x, Φ.torusPoint x),
      ((Φ.point x).2.2 : FibreSphere K)) = _ at h
    rw [f.collapseFun_of_le_norm _ _ hv] at h
    exact eq_zero_of_inverse_twistOp (OnePoint.coe_injective h)
  obtain ⟨a, ha, hp⟩ := exists_collarPoint_eq_of_le (Φ.discPoint x) (Φ.torusPoint x) hv
  refine ⟨hw, a, ha, hp, ?_⟩
  have h₁ : f.toFun (y₁.collar.toFun a, 0) = f.toFun (Φ.faceQ f x, 0) := by
    rw [Φ.apply_faceQ f hs hf hx, f.collar a ha, hp, map_zero, facePre, hw]
  exact (congrArg Prod.fst (f.isOpenEmbedding.injective h₁)).symm

omit hs hf

def faceHomotopy : ContinuousMap.HomotopyRel
    ⟨fun q => (f.toFun (q, 0)).1, continuous_fst.comp
      (f.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))⟩
    y₁.map (y₁.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2}) :=
  f.homotopic.some

def faceData (s : ℝ) (x : Φ.Total) : EuclideanSpace ℝ (Fin (k + 1)) × Torus n :=
  (hemiBall s (y₁.map (Φ.faceQ f x)).1.1,
    (faceHomotopy f (projIcc 0 1 zero_le_one (2 * ‖(Φ.point x).2.1‖ - 1), Φ.faceQ f x)).2)

include hs hf

theorem continuousOn_faceData : ContinuousOn (Φ.faceData f s) (Φ.faceSet s) := by
  have hq := Φ.continuousOn_faceQ f hs hf
  have h₁ : ContinuousOn (fun x => ((y₁.map (Φ.faceQ f x)).1 : EuclideanSpace ℝ (Fin k)))
      (Φ.faceSet s) :=
    continuous_subtype_val.comp_continuousOn
      (continuous_fst.comp_continuousOn (y₁.map.continuous.comp_continuousOn hq))
  have h₂ : ContinuousOn (fun x => projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(Φ.point x).2.1‖ - 1))
      (Φ.faceSet s) :=
    (continuous_projIcc.comp
      ((continuous_const.mul Φ.continuous_ball.norm).sub continuous_const)).continuousOn
  exact ((contDiff_hemiBall s).continuous.comp_continuousOn h₁).prodMk
    (continuous_snd.comp_continuousOn
      ((faceHomotopy f).continuous.comp_continuousOn (h₂.prodMk hq)))

omit hs hf

theorem faceData_of_collar (s : ℝ) {x : Φ.Total} {a : collarDomain k n ⊤}
    (ha : (a.1.2.2 : ℝ) ≤ 1 / 2) (hq : Φ.faceQ f x = y₁.collar.toFun a) :
    Φ.faceData f s x = (hemiBall s (collarPoint a.1 : Target k n).1.1,
      (collarPoint a.1 : Target k n).2) := by
  have h : ∀ t : unitInterval,
      faceHomotopy f (t, y₁.collar.toFun a) = y₁.map (y₁.collar.toFun a) := fun t =>
    (faceHomotopy f).eq_snd t ⟨a, ha, rfl⟩
  rw [faceData, hq, h, y₁.collar.map_toFun]

end Face

theorem faceData_overlap {x : Φ.Total} (hr : 1 / 2 ≤ ‖(Φ.point x).2.1‖)
    (h0 : (Φ.point x).2.1 (Fin.last k) = 0) : Φ.faceData e (-1) x = Φ.faceData e' 1 x := by
  have hl : x ∈ Φ.faceSet (-1) := ⟨hr, by rw [h0, mul_zero]⟩
  have hu : x ∈ Φ.faceSet 1 := ⟨hr, by rw [h0, mul_zero]⟩
  have hv : ‖(Φ.discPoint x).1‖ = 1 := by
    refine norm_eq_one_of_hemiCos (mem_closedBall_zero_iff.1 (Φ.discPoint x).2) ?_
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z (Fin.last k))
      (Φ.ball_eq_face (one_pow 2) hu)
    simp only [PiLp.smul_apply, hemiBall_last, one_mul, h0, smul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (lt_of_lt_of_le (by norm_num) hr).ne'
  have h34 : 3 / 4 ≤ ‖(Φ.discPoint x).1‖ := by
    rw [hv]
    norm_num
  obtain ⟨-, a, ha, hp, hq⟩ := Φ.faceQ_collar e neg_one_sq
    (fun r hr v p => levelValue_lower H hr v p) hl h34
  obtain ⟨-, a', ha', hp', hq'⟩ := Φ.faceQ_collar e' (one_pow 2)
    (fun r hr v p => levelValue_upper H hr v p) hu h34
  rw [Φ.faceData_of_collar e (-1) ha hq, Φ.faceData_of_collar e' 1 ha' hq', hp, hp']
  exact Prod.ext (hemiBall_neg_one_eq hv) rfl

open Classical in
def boundaryData (x : Φ.Total) : EuclideanSpace ℝ (Fin (k + 1)) × Torus n :=
  if (Φ.point x).2.1 (Fin.last k) ≤ 0 then Φ.faceData e (-1) x else Φ.faceData e' 1 x

theorem boundaryData_lower {x : Φ.Total} (hx : x ∈ Φ.faceSet (-1)) :
    Φ.boundaryData x = Φ.faceData e (-1) x := by
  have h : (Φ.point x).2.1 (Fin.last k) ≤ 0 := by
    have := hx.2
    linarith
  exact ite_eq_left h

theorem boundaryData_upper {x : Φ.Total} (hx : x ∈ Φ.faceSet 1) :
    Φ.boundaryData x = Φ.faceData e' 1 x := by
  by_cases h : (Φ.point x).2.1 (Fin.last k) ≤ 0
  · have h0 : (Φ.point x).2.1 (Fin.last k) = 0 := by
      have := hx.2
      linarith
    exact (ite_eq_left h).trans (Φ.faceData_overlap hx.1 h0)
  · exact ite_eq_right h

theorem mem_faceSet_or {x : Φ.Total} (hx : 1 / 2 ≤ ‖(Φ.point x).2.1‖) :
    x ∈ Φ.faceSet (-1) ∨ x ∈ Φ.faceSet 1 := by
  rcases le_total ((Φ.point x).2.1 (Fin.last k)) 0 with h | h
  · exact Or.inl ⟨hx, by linarith⟩
  · exact Or.inr ⟨hx, by linarith⟩

theorem continuousOn_boundaryData :
    ContinuousOn Φ.boundaryData {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖} := by
  have h₁ : ContinuousOn Φ.boundaryData (Φ.faceSet (-1)) :=
    (Φ.continuousOn_faceData e neg_one_sq (fun r hr v p => levelValue_lower H hr v p)).congr
      fun x hx => Φ.boundaryData_lower hx
  have h₂ : ContinuousOn Φ.boundaryData (Φ.faceSet 1) :=
    (Φ.continuousOn_faceData e' (one_pow 2) (fun r hr v p => levelValue_upper H hr v p)).congr
      fun x hx => Φ.boundaryData_upper hx
  exact (h₁.union_of_isClosed h₂ (Φ.isClosed_faceSet _) (Φ.isClosed_faceSet _)).mono
    fun x hx => Φ.mem_faceSet_or hx

theorem norm_boundaryData {x : Φ.Total} (hx : 1 / 2 ≤ ‖(Φ.point x).2.1‖) :
    ‖(Φ.boundaryData x).1‖ = 1 := by
  rcases Φ.mem_faceSet_or hx with h | h
  · rw [Φ.boundaryData_lower h]
    exact norm_hemiBall neg_one_sq _
  · rw [Φ.boundaryData_upper h]
    exact norm_hemiBall (one_pow 2) _

theorem exists_directionExtension : ∃ ν : C(Φ.Total, closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1),
    ∀ x, 1 / 2 ≤ ‖(Φ.point x).2.1‖ → (ν x).1 = (Φ.boundaryData x).1 := by
  have : TietzeExtension.{0} (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    Metric.instTietzeExtensionClosedBall ℝ 0 one_pos
  set A : Set Φ.Total := {x | 1 / 2 ≤ ‖(Φ.point x).2.1‖} with hA
  have hAc : IsClosed A := isClosed_le continuous_const Φ.continuous_ball.norm
  let g : C(A, closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun x => ⟨(Φ.boundaryData x.1).1, mem_closedBall_zero_iff.2 (Φ.norm_boundaryData x.2).le⟩,
      (continuousOn_iff_continuous_domRestrict.1
        (continuous_fst.comp_continuousOn Φ.continuousOn_boundaryData)).subtype_mk _⟩
  obtain ⟨ν, hν⟩ := g.exists_restrict_eq hAc
  exact ⟨ν, fun x hx => congrArg Subtype.val (DFunLike.congr_fun hν ⟨x, hx⟩)⟩

def directionExtension : C(Φ.Total, closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  Φ.exists_directionExtension.choose

def torusPart (x : Φ.Total) : Torus n :=
  if ‖(Φ.point x).2.1‖ ≤ 1 / 2 then Φ.torusPoint x else (Φ.boundaryData x).2

theorem faceData_snd_of_half {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ}
    (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    {x : Φ.Total} (hx : x ∈ Φ.faceSet s) (h : ‖(Φ.point x).2.1‖ = 1 / 2) :
    (Φ.faceData f s x).2 = Φ.torusPoint x := by
  have e₀ : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(Φ.point x).2.1‖ - 1) = 0 := by
    rw [h]
    exact projIcc_of_le_left zero_le_one (by norm_num)
  change (faceHomotopy f (projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(Φ.point x).2.1‖ - 1),
    Φ.faceQ f x)).2 = _
  rw [e₀, (faceHomotopy f).apply_zero]
  change (f.toFun (Φ.faceQ f x, 0)).1.2 = _
  rw [Φ.apply_faceQ f hs hf hx]
  rfl

theorem continuous_torusPart : Continuous Φ.torusPart := by
  refine continuous_if_le Φ.continuous_ball.norm continuous_const
    Φ.continuous_torusPoint.continuousOn
    (continuous_snd.comp_continuousOn Φ.continuousOn_boundaryData) fun x h => ?_
  rcases Φ.mem_faceSet_or h.ge with hx | hx
  · rw [Φ.boundaryData_lower hx]
    exact (Φ.faceData_snd_of_half e neg_one_sq (fun r hr v p => levelValue_lower H hr v p)
      hx h).symm
  · rw [Φ.boundaryData_upper hx]
    exact (Φ.faceData_snd_of_half e' (one_pow 2) (fun r hr v p => levelValue_upper H hr v p)
      hx h).symm

theorem smul_directionExtension_mem (x : Φ.Total) :
    ‖(Φ.point x).2.1‖ • (Φ.directionExtension x).1 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_norm]
  exact (mul_le_mul (Φ.norm_ball_le x) (mem_closedBall_zero_iff.1 (Φ.directionExtension x).2)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

def totalMap : C(Φ.Total, Target (k + 1) n) :=
  ⟨fun x => (⟨‖(Φ.point x).2.1‖ • (Φ.directionExtension x).1, Φ.smul_directionExtension_mem x⟩,
      Φ.torusPart x),
    ((Φ.continuous_ball.norm.smul (continuous_subtype_val.comp
      Φ.directionExtension.continuous)).subtype_mk _).prodMk Φ.continuous_torusPart⟩

theorem totalMap_of_half_le {x : Φ.Total} (hx : 1 / 2 ≤ ‖(Φ.point x).2.1‖) :
    ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      ‖(Φ.point x).2.1‖ • (Φ.boundaryData x).1 := by
  have h : (Φ.directionExtension x).1 = (Φ.boundaryData x).1 :=
    Φ.exists_directionExtension.choose_spec x hx
  rw [← h]
  rfl

theorem totalMap_snd_of_face {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ}
    (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    {x : Φ.Total} (hx : x ∈ Φ.faceSet s) (hb : Φ.boundaryData x = Φ.faceData f s x) :
    (Φ.totalMap x).2 = (Φ.faceData f s x).2 := by
  change Φ.torusPart x = _
  unfold torusPart
  split_ifs with h
  · exact (Φ.faceData_snd_of_half f hs hf hx (le_antisymm h hx.1)).symm
  · rw [hb]

theorem totalMap_lower {x : Φ.Total} (hx : x ∈ Φ.faceSet (-1)) :
    ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        ‖(Φ.point x).2.1‖ • (Φ.faceData e (-1) x).1 ∧
      (Φ.totalMap x).2 = (Φ.faceData e (-1) x).2 :=
  ⟨(Φ.totalMap_of_half_le hx.1).trans (by rw [Φ.boundaryData_lower hx]),
    Φ.totalMap_snd_of_face e neg_one_sq (fun r hr v p => levelValue_lower H hr v p) hx
      (Φ.boundaryData_lower hx)⟩

theorem totalMap_upper {x : Φ.Total} (hx : x ∈ Φ.faceSet 1) :
    ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        ‖(Φ.point x).2.1‖ • (Φ.faceData e' 1 x).1 ∧
      (Φ.totalMap x).2 = (Φ.faceData e' 1 x).2 :=
  ⟨(Φ.totalMap_of_half_le hx.1).trans (by rw [Φ.boundaryData_upper hx]),
    Φ.totalMap_snd_of_face e' (one_pow 2) (fun r hr v p => levelValue_upper H hr v p) hx
      (Φ.boundaryData_upper hx)⟩

theorem norm_totalMap {x : Φ.Total} (hx : ‖(Φ.point x).2.1‖ = 1) :
    ‖((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  have h : 1 / 2 ≤ ‖(Φ.point x).2.1‖ := by
    rw [hx]
    norm_num
  rw [Φ.totalMap_of_half_le h, hx, one_smul, Φ.norm_boundaryData h]

end LevelFunction

end Novikov.WallSurgery.Tori
