module

public import Novikov.WallSurgery.Tori.Normal.FaceData

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} {H : ContinuousMap.Homotopy e.collapse e'.collapse}

theorem contMDiffAt_into_opens {E H E' H' N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] {U : Opens P}
    {f : N → U} {x : N} (hc : ContinuousAt f x)
    (hf : ContMDiffAt I J ∞ (fun z => (f z).1) x) : ContMDiffAt I J ∞ f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨hc, hf.2⟩

theorem collar_eq_of_map_eq (y : StructureRep k n) (q : y.manifold) (a : collarDomain k n ⊤)
    (h : y.map q = collarPoint a.1) : q = y.collar.toFun a := by
  have hs : ∀ b : collarDomain k n ⊤,
      ‖((collarPoint b.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ = 1 - (b.1.2.2 : ℝ) / 2 := by
    intro b
    change ‖(1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin k))‖ = _
    have hb : (b.1.2.2 : ℝ) ≤ 1 := b.1.2.2.2.2
    rw [norm_smul, mem_sphere_zero_iff_norm.1 b.1.1.2, mul_one,
      Real.norm_of_nonneg (by linarith)]
  obtain ⟨b, rfl⟩ : q ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun, mem_preimage, h]
    refine ⟨a.1.1, trivial, 1 - (a.1.2.2 : ℝ) / 2, ?_, rfl⟩
    have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
    have h₂ : 0 ≤ (a.1.2.2 : ℝ) := a.1.2.2.2.1
    exact ⟨by linarith, by linarith⟩
  rw [y.collar.map_toFun] at h
  have h₁ : (b.1.2.2 : ℝ) = a.1.2.2 := by
    have e : ‖((collarPoint b.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ =
        ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ :=
      congrArg (fun z : Target k n => ‖(z.1 : EuclideanSpace ℝ (Fin k))‖) h
    rw [hs, hs] at e
    linarith
  have h₂ := congrArg (fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k))) h
  change (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin k)) =
    (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k)) at h₂
  rw [h₁] at h₂
  have h₃ : (a.1.2.2 : ℝ) < 1 := a.2.2
  have h₄ : 1 - (a.1.2.2 : ℝ) / 2 ≠ 0 := by
    have : (0 : ℝ) < 1 - (a.1.2.2 : ℝ) / 2 := by linarith
    exact this.ne'
  exact (y.collar.eq_iff b a).2 ⟨Subtype.ext (smul_right_injective _ h₄ h₂),
    congrArg Prod.snd h, Subtype.ext h₁⟩

def collarSource (a : collarDomain (k + 1) n (equatorBand k)) : LevelAmbient K k n :=
  (fun i => circleOf (a.1.2.1 i : AddCircle (1 : ℝ)),
    (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))), 0)

theorem collarRadius (a : collarDomain (k + 1) n (equatorBand k)) :
    1 / 2 < 1 - (a.1.2.2 : ℝ) / 2 ∧ 1 - (a.1.2.2 : ℝ) / 2 ≤ 1 := by
  have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
  have h₂ : 0 ≤ (a.1.2.2 : ℝ) := a.1.2.2.2.1
  exact ⟨by linarith, by linarith⟩

theorem norm_collarSource (a : collarDomain (k + 1) n (equatorBand k)) :
    ‖(collarSource (K := K) a).2.1‖ = 1 - (a.1.2.2 : ℝ) / 2 := by
  change ‖(1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
    Real.norm_of_nonneg (le_trans (by norm_num) (collarRadius a).1.le)]

theorem levelValue_collarSource (a : collarDomain (k + 1) n (equatorBand k)) :
    levelValue H (collarSource a) = ((0 : Fibre K) : FibreSphere K) := by
  have hr := collarRadius a
  have hz : |(collarSource (K := K) a).2.1 (Fin.last k)| <
      sin (π / 8) * ‖(collarSource (K := K) a).2.1‖ := by
    rw [norm_collarSource]
    change |(1 - (a.1.2.2 : ℝ) / 2) * (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < _
    have h₀ : 0 < 1 - (a.1.2.2 : ℝ) / 2 := lt_trans (by norm_num) hr.1
    rw [abs_mul, abs_of_pos h₀, mul_comm (sin (π / 8))]
    exact mul_lt_mul_of_pos_left a.2.1 h₀
  have h := (levelValue_band H (collarSource a)
    (by rw [norm_collarSource]; exact le_trans (by norm_num) hr.1.le) hz).2
  rw [h]
  exact congrArg _ (map_zero _)

theorem collarSource_mem (a : collarDomain (k + 1) n (equatorBand k)) :
    collarSource a ∈ levelDom H :=
  mem_levelDom_of_eq H (fun _ => circleOf_ne_zero _) (levelValue_collarSource a)

namespace LevelFunction

variable (Φ : LevelFunction H)

theorem faceData_eq_of_norm {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ}
    (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    {x : Φ.Total} (hx : x ∈ Φ.faceSet s) (hv : 3 / 4 ≤ ‖(Φ.discPoint x).1‖) :
    Φ.faceData f s x = (hemiBall s (Φ.discPoint x).1, Φ.torusPoint x) := by
  obtain ⟨-, a, ha, hp, hq⟩ := Φ.faceQ_collar f hs hf hx hv
  rw [Φ.faceData_of_collar f s ha hq, hp]
  rfl

theorem toFun_collarSource (a : collarDomain (k + 1) n (equatorBand k)) :
    Φ.toFun (collarSource a) = 0 := by
  rw [Φ.eq_of_le _ (collarSource_mem a) (by rw [norm_collarSource]; exact (collarRadius a).1.le)]
  exact levelFun_of_eq H (levelValue_collarSource a)

def collarMap (a : collarDomain (k + 1) n (equatorBand k)) : Φ.Total :=
  Φ.levelPoint (collarSource a) (collarSource_mem a) (fun _ => norm_circleOf _)
    (by rw [norm_collarSource]; exact (collarRadius a).2) (Φ.toFun_collarSource a)

theorem point_collarMap (a : collarDomain (k + 1) n (equatorBand k)) :
    Φ.point (Φ.collarMap a) = collarSource a :=
  Φ.point_levelPoint _ _ _ _ _

theorem totalMap_collarMap (a : collarDomain (k + 1) n (equatorBand k)) :
    Φ.totalMap (Φ.collarMap a) = collarPoint a.1 := by
  set x := Φ.collarMap a with hx
  have hr := collarRadius a
  have h0 : 0 < 1 - (a.1.2.2 : ℝ) / 2 := lt_trans (by norm_num) hr.1
  have hp : Φ.point x = collarSource a := Φ.point_collarMap a
  have hn : ‖(Φ.point x).2.1‖ = 1 - (a.1.2.2 : ℝ) / 2 := by rw [hp, norm_collarSource]
  have hb : (Φ.point x).2.1 =
      (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [hp]
    rfl
  have hv : 3 / 4 ≤ ‖(Φ.discPoint x).1‖ := by
    change 3 / 4 ≤ ‖discArcsin (initCoords (‖(Φ.point x).2.1‖⁻¹ • (Φ.point x).2.1))‖
    rw [hn, hb, inv_smul_smul₀ h0.ne']
    exact (three_quarters_lt_norm_discArcsin (mem_sphere_zero_iff_norm.1 a.1.1.2) a.2.1).le
  have ht : Φ.torusPoint x = torusMk a.1.2.1 := funext fun i => by
    change torusOf ((Φ.point x).1 i) = _
    rw [hp]
    exact torusOf_circleOf _
  have key : ∀ (s : ℝ), s ^ 2 = 1 → x ∈ Φ.faceSet s →
      ((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        ‖(Φ.point x).2.1‖ • hemiBall s (Φ.discPoint x).1 →
      (Φ.totalMap x).2 = Φ.torusPoint x → Φ.totalMap x = collarPoint a.1 := by
    intro s hs hm h₁ h₂
    refine Prod.ext (Subtype.ext ?_) (h₂.trans ht)
    rw [h₁, ← Φ.ball_eq_face hs hm, hb]
    rfl
  have hA : 1 / 2 ≤ ‖(Φ.point x).2.1‖ := by
    rw [hn]
    exact hr.1.le
  rcases Φ.mem_faceSet_or hA with hm | hm
  · have hd := Φ.faceData_eq_of_norm e neg_one_sq
      (fun r hr v p => levelValue_lower H hr v p) hm hv
    obtain ⟨h₁, h₂⟩ := Φ.totalMap_lower hm
    rw [hd] at h₁ h₂
    exact key (-1) neg_one_sq hm h₁ h₂
  · have hd := Φ.faceData_eq_of_norm e' (one_pow 2)
      (fun r hr v p => levelValue_upper H hr v p) hm hv
    obtain ⟨h₁, h₂⟩ := Φ.totalMap_upper hm
    rw [hd] at h₁ h₂
    exact key 1 (one_pow 2) hm h₁ h₂

theorem collarMap_eq_iff (a b : collarDomain (k + 1) n (equatorBand k)) :
    Φ.collarMap a = Φ.collarMap b ↔
      a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2 := by
  constructor
  · intro h
    have h' : collarSource (K := K) a = collarSource b := by
      rw [← Φ.point_collarMap, ← Φ.point_collarMap, h]
    have hn := congrArg (fun p : LevelAmbient K k n => ‖p.2.1‖) h'
    simp only [norm_collarSource] at hn
    have hs : (a.1.2.2 : ℝ) = b.1.2.2 := by linarith
    have hb := congrArg (fun p : LevelAmbient K k n => p.2.1) h'
    change (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) at hb
    rw [← hs] at hb
    have h0 : 1 - (a.1.2.2 : ℝ) / 2 ≠ 0 := (lt_trans (by norm_num) (collarRadius a).1).ne'
    refine ⟨Subtype.ext (smul_right_injective _ h0 hb), funext fun i => ?_, Subtype.ext hs⟩
    have hc := congrArg (fun p : LevelAmbient K k n => torusOf (p.1 i)) h'
    simp only [collarSource, torusOf_circleOf] at hc
    exact hc
  · rintro ⟨h₁, h₂, h₃⟩
    refine Φ.point_injective ?_
    rw [Φ.point_collarMap, Φ.point_collarMap]
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ rfl)
    · exact congrArg circleOf (congrFun h₂ i)
    · change (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [h₁, h₃]
      rfl

theorem exists_collarMap_eq {x : Φ.Total} (hr : 1 / 2 < ‖(Φ.point x).2.1‖)
    (hu : (Φ.boundaryData x).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (hband : (⟨(Φ.boundaryData x).1, hu⟩ : HandleSphere (k + 1)) ∈ equatorBand k)
    {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁) {s : ℝ} (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    (hm : x ∈ Φ.faceSet s) (hd : Φ.boundaryData x = Φ.faceData f s x) :
    ∃ a, Φ.collarMap a = x := by
  set q := Φ.faceQ f x with hq
  set z := (y₁.map q).1 with hz
  have hu1 : (Φ.boundaryData x).1 = hemiBall s z.1 := by
    rw [hd]
    rfl
  have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hz34 : 3 / 4 ≤ ‖z.1‖ := by
    refine (three_quarters_lt_norm_of_hemiCos ?_).le
    have h : |(Φ.boundaryData x).1 (Fin.last k)| < sin (π / 8) := hband
    rw [hu1, hemiBall_last, abs_mul] at h
    have hs1 : |s| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hs, one_pow]
    rw [hs1, one_mul] at h
    exact (le_abs_self _).trans_lt h
  obtain ⟨a₁, ha₁, hp₁⟩ := exists_collarPoint_eq_of_le z (y₁.map q).2 hz34
  have hqa : q = y₁.collar.toFun a₁ := collar_eq_of_map_eq y₁ q a₁ hp₁.symm
  have hpre : Φ.facePre x = (y₁.map q, 0) := by
    rw [← Φ.apply_faceQ f hs hf hm, ← hq, hqa, f.collar a₁ ha₁, map_zero,
      y₁.collar.map_toFun]
  have hv : (Φ.discPoint x).1 = z.1 :=
    congrArg (fun p : Target k n × Fibre K => (p.1.1 : EuclideanSpace ℝ (Fin k))) hpre
  have ht : Φ.torusPoint x = (y₁.map q).2 :=
    congrArg (fun p : Target k n × Fibre K => p.1.2) hpre
  have hw : (Φ.point x).2.2 = 0 := congrArg Prod.snd hpre
  have hlift : ∀ i, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = Φ.torusPoint x i := fun i =>
    QuotientAddGroup.mk_surjective _
  choose t ht' using hlift
  have h1 : ‖(Φ.point x).2.1‖ ≤ 1 := Φ.norm_ball_le x
  have hI : 2 * (1 - ‖(Φ.point x).2.1‖) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt : 2 * (1 - ‖(Φ.point x).2.1‖) < 1 := by linarith
  let a : collarDomain (k + 1) n (equatorBand k) :=
    ⟨(⟨(Φ.boundaryData x).1, hu⟩, t, ⟨_, hI⟩), hband, hlt⟩
  refine ⟨a, Φ.point_injective ?_⟩
  rw [Φ.point_collarMap]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ hw.symm)
  · change circleOf (t i : AddCircle (1 : ℝ)) = (Φ.point x).1 i
    have h := norm_mul_circleOf_torusOf ((Φ.point x).1 i)
    rw [Φ.norm_circle, Complex.ofReal_one, one_mul] at h
    rw [ht']
    exact h
  · change (1 - 2 * (1 - ‖(Φ.point x).2.1‖) / 2) • (Φ.boundaryData x).1 = (Φ.point x).2.1
    have e₁ : 1 - 2 * (1 - ‖(Φ.point x).2.1‖) / 2 = ‖(Φ.point x).2.1‖ := by ring
    rw [e₁, hu1, ← hv]
    exact (Φ.ball_eq_face hs hm).symm

theorem range_collarMap :
    range Φ.collarMap = Φ.totalMap ⁻¹' collarImage (k + 1) n (equatorBand k) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨a, rfl⟩
    rw [mem_preimage, Φ.totalMap_collarMap]
    exact ⟨a.1.1, a.2.1, _, ⟨(collarRadius a).1, (collarRadius a).2⟩, rfl⟩
  obtain ⟨u, hu, r, hr, h⟩ := hx
  have hun : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hr0 : 0 < r := lt_trans (by norm_num) hr.1
  have hn : ‖((Φ.totalMap x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = r := by
    rw [h, norm_smul, hun, mul_one, Real.norm_of_nonneg hr0.le]
  have hrb : 1 / 2 < ‖(Φ.point x).2.1‖ := by
    refine lt_of_lt_of_le hr.1 ?_
    rw [← hn]
    change ‖‖(Φ.point x).2.1‖ • (Φ.directionExtension x).1‖ ≤ _
    rw [norm_smul, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (Φ.directionExtension x).2)
  have hm := Φ.totalMap_of_half_le hrb.le
  have hd := Φ.norm_boundaryData hrb.le
  have hrn : r = ‖(Φ.point x).2.1‖ := by
    rw [← hn, hm, norm_smul, norm_norm, hd, mul_one]
  have hbu : (Φ.boundaryData x).1 = u := by
    refine smul_right_injective _ hr0.ne' ?_
    change r • (Φ.boundaryData x).1 = r • (u : EuclideanSpace ℝ (Fin (k + 1)))
    rw [← h, hm, hrn]
  have hus : (Φ.boundaryData x).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    mem_sphere_zero_iff_norm.2 hd
  have hband : (⟨(Φ.boundaryData x).1, hus⟩ : HandleSphere (k + 1)) ∈ equatorBand k := by
    have e : (⟨(Φ.boundaryData x).1, hus⟩ : HandleSphere (k + 1)) = u := Subtype.ext hbu
    rw [e]
    exact hu
  rcases Φ.mem_faceSet_or hrb.le with hf | hf
  · exact Φ.exists_collarMap_eq hrb hus hband e neg_one_sq
      (fun r hr v p => levelValue_lower H hr v p) hf (Φ.boundaryData_lower hf)
  · exact Φ.exists_collarMap_eq hrb hus hband e' (one_pow 2)
      (fun r hr v p => levelValue_upper H hr v p) hf (Φ.boundaryData_upper hf)

theorem contMDiff_point :
    ContMDiff (manifoldModel (k + n + 1)) 𝓘(ℝ, LevelAmbient K k n) ∞ Φ.point :=
  (levelCoords K k n).contDiff.contMDiff.comp Φ.levelSet.contMDiff_val

theorem contMDiff_collarSource :
    ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n) ∞
      (collarSource (K := K) (k := k) (n := n)) := by
  have hv : ContMDiff (collarModel (k + 1) n)
      ((𝓡 (k + 1 - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))) ∞
      (Subtype.val : collarDomain (k + 1) n (equatorBand k) → _) := contMDiff_subtype_val
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hu : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) =>
        (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    (contMDiff_coe_sphere (n := k)).comp (contMDiff_fst.comp hv)
  have ht : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => a.1.2.1 :=
    contMDiff_fst.comp (contMDiff_snd.comp hv)
  have hs : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, ℝ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => (a.1.2.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp hv))
  have h₁ : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℂ) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => (collarSource (K := K) a).1 := by
    have h : ContDiff ℝ ∞ fun t : Fin n → ℝ => fun i => circleOf (t i : AddCircle (1 : ℝ)) :=
      contDiff_pi.2 fun i => contDiff_circleOf.comp (contDiff_pi.1 contDiff_id i)
    exact h.contMDiff.comp ht
  have h₂ : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      fun a : collarDomain (k + 1) n (equatorBand k) => (collarSource (K := K) a).2.1 := by
    have h : ContDiff ℝ ∞ fun r : ℝ => 1 - r / 2 := contDiff_const.sub (contDiff_id.div_const _)
    exact (h.contMDiff.comp hs).smul hu
  exact h₁.prodMk_space (h₂.prodMk_space contMDiff_const)

theorem contMDiff_collarMap :
    ContMDiff (collarModel (k + 1) n) (manifoldModel (k + n + 1)) ∞ Φ.collarMap := by
  refine contMDiffOn_univ.1 (Φ.levelSet.contMDiffOn_codRestrict isOpen_univ ?_)
  exact ((levelCoords K k n).symm.contDiff.contMDiff.comp contMDiff_collarSource).contMDiffOn

theorem isLocalDiffeomorph_collarMap :
    IsLocalDiffeomorph (collarModel (k + 1) n) (manifoldModel (k + n + 1)) ∞ Φ.collarMap := by
  intro a₀
  set t₀ := a₀.1.2.1 with ht₀
  set c : Fin n → ℂ := fun i => circleOf (t₀ i : AddCircle (1 : ℝ)) with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => circleOf_ne_zero _
  set θ : Fin n → ℂ → ℝ := fun i z => t₀ i + Complex.arg (z / c i) / (2 * π) with hθ
  set S : Set (collarDomain (k + 1) n (equatorBand k)) := {a | ∀ i, |a.1.2.1 i - t₀ i| < 1 / 4}
    with hS
  set T : Set Φ.Total := {x | (1 / 2 < ‖(Φ.point x).2.1‖ ∧
    |(Φ.point x).2.1 (Fin.last k)| < sin (π / 8) * ‖(Φ.point x).2.1‖) ∧
      ∀ i, 0 < ((Φ.point x).1 i / c i).re} with hT
  have hSo : IsOpen S := by
    simp only [hS, ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    exact (((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
      continuous_subtype_val))).sub continuous_const).abs
  have hTo : IsOpen T := by
    have h₁ : Continuous fun x : Φ.Total => (Φ.point x).2.1 := Φ.continuous_ball
    have h₂ : IsOpen {x : Φ.Total | ∀ i, 0 < ((Φ.point x).1 i / c i).re} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
        (Complex.continuous_re.comp (((continuous_apply i).comp
          (continuous_fst.comp Φ.continuous_point)).div_const _))
    exact ((isOpen_lt continuous_const h₁.norm).inter (isOpen_lt
      ((PiLp.continuous_apply 2 _ (Fin.last k)).comp h₁).abs
      (continuous_const.mul h₁.norm))).inter h₂
  have hb0 : ∀ x ∈ T, (Φ.point x).2.1 ≠ 0 := fun x hx =>
    norm_pos_iff.1 (lt_trans (by norm_num) hx.1.1)
  have hI : ∀ x ∈ T, 2 * (1 - ‖(Φ.point x).2.1‖) ∈ Ico (0 : ℝ) 1 := by
    intro x hx
    have h₁ := Φ.norm_ball_le x
    have h₂ := hx.1.1
    exact ⟨by linarith, by linarith⟩
  have hband : ∀ (x : Φ.Total) (hx : x ∈ T),
      spherePoint (Φ.point x).2.1 (hb0 x hx) ∈ equatorBand k := by
    intro x hx
    have h0 : 0 < ‖(Φ.point x).2.1‖ := norm_pos_iff.2 (hb0 x hx)
    change |‖(Φ.point x).2.1‖⁻¹ * (Φ.point x).2.1 (Fin.last k)| < sin (π / 8)
    rw [abs_mul, abs_inv, abs_norm, inv_mul_lt_iff₀ h0, mul_comm]
    exact hx.1.2
  classical
  let g : Φ.Total → collarDomain (k + 1) n (equatorBand k) := fun x =>
    if hx : x ∈ T then
      ⟨(spherePoint (Φ.point x).2.1 (hb0 x hx), fun i => θ i ((Φ.point x).1 i),
        projIcc 0 1 zero_le_one (2 * (1 - ‖(Φ.point x).2.1‖))), hband x hx, by
        change ((projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖(Φ.point x).2.1‖)) : unitInterval) : ℝ)
          < 1
        rw [projIcc_of_mem zero_le_one (Ico_subset_Icc_self (hI x hx))]
        exact (hI x hx).2⟩
    else a₀
  have hg : ∀ x (hx : x ∈ T), (g x).1 = (spherePoint (Φ.point x).2.1 (hb0 x hx),
      (fun i => θ i ((Φ.point x).1 i)),
      projIcc 0 1 zero_le_one (2 * (1 - ‖(Φ.point x).2.1‖))) := fun x hx => by
    simp only [g, dite_eq_left hx]
  have hθc : ∀ (i : Fin n) (t : ℝ), |t - t₀ i| < 1 / 4 →
      circleOf (t : AddCircle (1 : ℝ)) / c i =
        Complex.exp ((2 * π * (t - t₀ i) : ℝ) * Complex.I) := by
    intro i t _
    rw [hc]
    dsimp only
    rw [circleOf_coe, circleOf_coe, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hmS : ∀ a ∈ S, Φ.collarMap a ∈ T := by
    intro a ha
    have hr := collarRadius a
    have h0 : 0 < 1 - (a.1.2.2 : ℝ) / 2 := lt_trans (by norm_num) hr.1
    refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
    · rw [Φ.point_collarMap, norm_collarSource]
      exact hr.1
    · rw [Φ.point_collarMap, norm_collarSource]
      change |(1 - (a.1.2.2 : ℝ) / 2) * (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < _
      rw [abs_mul, abs_of_pos h0, mul_comm (sin (π / 8))]
      exact mul_lt_mul_of_pos_left a.2.1 h0
    · rw [Φ.point_collarMap]
      change 0 < (circleOf (a.1.2.1 i : AddCircle (1 : ℝ)) / c i).re
      rw [hθc i _ (ha i), Complex.exp_ofReal_mul_I_re]
      have h := abs_lt.1 (ha i)
      exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
  have hgS : ∀ x ∈ T, g x ∈ S := by
    intro x hx i
    rw [hg x hx]
    change |t₀ i + Complex.arg ((Φ.point x).1 i / c i) / (2 * π) - t₀ i| < 1 / 4
    have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hx.2 i))
    rw [add_sub_cancel_left, abs_div, abs_of_pos two_pi_pos, div_lt_iff₀ two_pi_pos]
    linarith
  have hleft : ∀ a ∈ S, g (Φ.collarMap a) = a := by
    intro a ha
    have hm := hmS a ha
    have hr := collarRadius a
    have h0 : 0 < 1 - (a.1.2.2 : ℝ) / 2 := lt_trans (by norm_num) hr.1
    refine Subtype.ext ((hg _ hm).trans (Prod.ext (Subtype.ext ?_) (Prod.ext
      (funext fun i => ?_) ?_)))
    · change ‖(Φ.point (Φ.collarMap a)).2.1‖⁻¹ • (Φ.point (Φ.collarMap a)).2.1 = _
      rw [Φ.point_collarMap, norm_collarSource]
      exact inv_smul_smul₀ h0.ne' _
    · change t₀ i + Complex.arg ((Φ.point (Φ.collarMap a)).1 i / c i) / (2 * π) = a.1.2.1 i
      rw [Φ.point_collarMap]
      change t₀ i + Complex.arg (circleOf (a.1.2.1 i : AddCircle (1 : ℝ)) / c i) / (2 * π) = _
      have h := abs_lt.1 (ha i)
      rw [hθc i _ (ha i), Complex.arg_exp_mul_I, (toIocMod_eq_self two_pi_pos).2
        ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩]
      field_simp
      ring
    · change projIcc 0 1 zero_le_one (2 * (1 - ‖(Φ.point (Φ.collarMap a)).2.1‖)) = a.1.2.2
      rw [Φ.point_collarMap, norm_collarSource]
      have e₁ : 2 * (1 - (1 - (a.1.2.2 : ℝ) / 2)) = a.1.2.2 := by ring
      rw [e₁, projIcc_val]
  have hright : ∀ x ∈ T, Φ.collarMap (g x) = x := by
    intro x hx
    have h0 : 0 < ‖(Φ.point x).2.1‖ := norm_pos_iff.2 (hb0 x hx)
    refine Φ.point_injective ?_
    have hw : (Φ.point x).2.2 = 0 := by
      have h₁ := Φ.levelFun_point hx.1.1.le
      rw [(levelValue_band H (Φ.point x) (le_trans (by norm_num) hx.1.1.le) hx.1.2).2] at h₁
      exact eq_zero_of_inverse_twistOp (OnePoint.coe_injective h₁)
    rw [Φ.point_collarMap]
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ hw.symm)
    · change circleOf ((g x).1.2.1 i : AddCircle (1 : ℝ)) = (Φ.point x).1 i
      rw [hg x hx]
      change circleOf ((t₀ i + Complex.arg ((Φ.point x).1 i / c i) / (2 * π) : ℝ) :
        AddCircle (1 : ℝ)) = _
      have hz : ‖(Φ.point x).1 i / c i‖ = 1 := by
        rw [norm_div, Φ.norm_circle, hc]
        dsimp only
        rw [norm_circleOf, div_one]
      have h₁ := Complex.norm_mul_exp_arg_mul_I ((Φ.point x).1 i / c i)
      rw [hz, Complex.ofReal_one, one_mul] at h₁
      have h₂ : circleOf ((t₀ i + Complex.arg ((Φ.point x).1 i / c i) / (2 * π) : ℝ) :
          AddCircle (1 : ℝ)) =
          c i * Complex.exp (Complex.arg ((Φ.point x).1 i / c i) * Complex.I) := by
        rw [hc]
        dsimp only
        rw [circleOf_coe, circleOf_coe, ← Complex.exp_add]
        congr 1
        have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
        push_cast
        field_simp
      rw [h₂, h₁, mul_div_cancel₀ _ (hc0 i)]
    · change (1 - ((g x).1.2.2 : ℝ) / 2) • ((g x).1.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [hg x hx]
      change (1 - ((projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖(Φ.point x).2.1‖)) :
        unitInterval) : ℝ) / 2) • (‖(Φ.point x).2.1‖⁻¹ • (Φ.point x).2.1) = _
      rw [projIcc_of_mem zero_le_one (Ico_subset_Icc_self (hI x hx))]
      change (1 - 2 * (1 - ‖(Φ.point x).2.1‖) / 2) • _ = _
      have e₁ : 1 - 2 * (1 - ‖(Φ.point x).2.1‖) / 2 = ‖(Φ.point x).2.1‖ := by ring
      rw [e₁, smul_inv_smul₀ h0.ne']
  have hgs : ContMDiffOn (manifoldModel (k + n + 1)) (collarModel (k + 1) n) ∞ g T := by
    intro x₀ hx₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hTn : T ∈ 𝓝 x₀ := hTo.mem_nhds hx₀
    have hp := Φ.contMDiff_point x₀
    have hb : ContMDiffAt (manifoldModel (k + n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (fun x => (Φ.point x).2.1) x₀ :=
      (show ContDiff ℝ ∞ fun p : LevelAmbient K k n => p.2.1 from
        contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt.comp x₀ hp
    have hn : ContMDiffAt (manifoldModel (k + n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun x => ‖(Φ.point x).2.1‖) x₀ :=
      (contDiffAt_norm ℝ (hb0 x₀ hx₀)).contMDiffAt.comp x₀ hb
    have hsphere : ContMDiffAt (manifoldModel (k + n + 1)) (𝓡 k) ∞
        (fun x => (g x).1.1) x₀ := by
      let U : Opens (EuclideanSpace ℝ (Fin (k + 1))) := ⟨{v | v ≠ 0}, isOpen_ne⟩
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
          fun z : U => ‖(z : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
            (z : EuclideanSpace ℝ (Fin (k + 1))) := by
        intro z
        have h : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) => ‖w‖⁻¹ • w) z.1 :=
          ((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul contDiffAt_id
        exact (contMDiffAt_iff_contDiffAt.2 h).comp z (contMDiff_subtype_val z)
      have hs := hf.codRestrict_sphere (n := k) fun z =>
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) z.2)
      let G : Φ.Total → U := fun x =>
        if h : (Φ.point x).2.1 ≠ 0 then ⟨_, h⟩ else ⟨_, hb0 x₀ hx₀⟩
      have hG : (fun x => (G x).1) =ᶠ[𝓝 x₀] fun x => (Φ.point x).2.1 := by
        filter_upwards [hTn] with x hx
        simp only [G, dite_eq_left (hb0 x hx)]
      have hGc : ContinuousAt G x₀ :=
        IsInducing.subtypeVal.continuousAt_iff.2 (hb.continuousAt.congr hG.symm)
      have hGs := contMDiffAt_into_opens hGc (hb.congr_of_eventuallyEq hG)
      refine ((hs (G x₀)).comp x₀ hGs).congr_of_eventuallyEq ?_
      filter_upwards [hTn] with x hx
      refine Subtype.ext ?_
      change ((g x).1.1 : EuclideanSpace ℝ (Fin (k + 1))) = ‖(G x).1‖⁻¹ • (G x).1
      rw [hg x hx]
      simp only [G, dite_eq_left (hb0 x hx)]
      rfl
    have hθs : ContMDiffAt (manifoldModel (k + n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun x => (g x).1.2.1) x₀ := by
      have h : ContDiffAt ℝ ∞ (fun p : LevelAmbient K k n => fun i => θ i (p.1 i))
          (Φ.point x₀) := by
        refine contDiffAt_pi.2 fun i => contDiffAt_const.add (ContDiffAt.div_const ?_ _)
        have h₁ : (Φ.point x₀).1 i / c i ∈ Complex.slitPlane := Or.inl (hx₀.2 i)
        have h₂ : ContDiffAt ℝ ∞ (fun p : LevelAmbient K k n => p.1 i / c i) (Φ.point x₀) :=
          (show ContDiff ℝ ∞ (fun p : LevelAmbient K k n => p.1 i) from
            contDiff_pi.1 contDiff_fst i).contDiffAt.div_const _
        have h₃ := ((Complex.contDiffAt_log (n := ∞) h₁).restrict_scalars ℝ).comp
          (Φ.point x₀) h₂
        refine (Complex.imCLM.contDiff.contDiffAt.comp (Φ.point x₀) h₃).congr_of_eventuallyEq
          (Eventually.of_forall fun p => ?_)
        exact (Complex.log_im _).symm
      refine (h.contMDiffAt.comp x₀ hp).congr_of_eventuallyEq ?_
      filter_upwards [hTn] with x hx
      rw [hg x hx]
      rfl
    have hss : ContMDiffAt (manifoldModel (k + n + 1)) (𝓡∂ 1) ∞ (fun x => (g x).1.2.2) x₀ := by
      have hr : ContMDiffOn (manifoldModel (k + n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun x => 2 * (1 - ‖(Φ.point x).2.1‖)) T := by
        intro x hx
        refine ContMDiffAt.contMDiffWithinAt ?_
        have h : ContDiffAt ℝ ∞ (fun p : LevelAmbient K k n => 2 * (1 - ‖p.2.1‖)) (Φ.point x) :=
          contDiffAt_const.mul (contDiffAt_const.sub
            (ContDiffAt.norm ℝ (contDiffAt_fst.comp _ contDiffAt_snd) (hb0 x hx)))
        exact h.contMDiffAt.comp x (Φ.contMDiff_point x)
      have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      have h := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp hr
        fun x hx => Ico_subset_Icc_self (hI x hx)
      refine (h.contMDiffAt hTn).congr_of_eventuallyEq ?_
      filter_upwards [hTn] with x hx
      rw [hg x hx]
      rfl
    have hgc : ContinuousAt g x₀ :=
      IsInducing.subtypeVal.continuousAt_iff.2
        (hsphere.continuousAt.prodMk (hθs.continuousAt.prodMk hss.continuousAt))
    exact contMDiffAt_into_opens hgc (hsphere.prodMk (hθs.prodMk hss))
  let D : PartialDiffeomorph (collarModel (k + 1) n) (manifoldModel (k + n + 1))
      (collarDomain (k + 1) n (equatorBand k)) Φ.Total ∞ :=
    { toFun := Φ.collarMap
      invFun := g
      source := S ∩ Φ.collarMap ⁻¹' T
      target := T ∩ g ⁻¹' S
      map_source' := fun a ha => ⟨ha.2, by
        change g (Φ.collarMap a) ∈ S
        rw [hleft a ha.1]
        exact ha.1⟩
      map_target' := fun x hx => ⟨hx.2, by
        change Φ.collarMap (g x) ∈ T
        rw [hright x hx.1]
        exact hx.1⟩
      left_inv' := fun a ha => hleft a ha.1
      right_inv' := fun x hx => hright x hx.1
      open_source := hSo.inter (hTo.preimage Φ.contMDiff_collarMap.continuous)
      open_target := hgs.continuousOn.isOpen_inter_preimage hTo hSo
      contMDiffOn_toFun := Φ.contMDiff_collarMap.contMDiffOn
      contMDiffOn_invFun := hgs.mono inter_subset_left }
  have h₀ : a₀ ∈ S := fun i => by
    rw [ht₀, sub_self, abs_zero]
    norm_num
  exact D.isLocalDiffeomorphAt _ _ _ ⟨h₀, hmS a₀ h₀⟩

end LevelFunction

end Novikov.WallSurgery.Tori
