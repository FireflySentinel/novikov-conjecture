module

public import OAI.Topology.HomotopyGroup.HomotopyExtension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open Set Function Matrix Module
open scoped InnerProductSpace

namespace Novikov

variable {q k : ℕ}

def frameMap (A : Matrix (Fin q) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem continuous_frameMap : Continuous (frameMap : Matrix (Fin q) (Fin k) ℝ → _) :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin q) (n := Fin k)).trans
    LinearMap.toContinuousLinearMap).toLinearMap.continuous_of_finiteDimensional

theorem frameMap_mul {l : ℕ} (A : Matrix (Fin q) (Fin k) ℝ) (B : Matrix (Fin k) (Fin l) ℝ) :
    frameMap (A * B) = (frameMap A).comp (frameMap B) := by
  ext v i
  simp [frameMap, Matrix.mulVec_mulVec]

theorem frameMap_one : frameMap (1 : Matrix (Fin k) (Fin k) ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext v i
  simp [frameMap]

theorem adjoint_frameMap (A : Matrix (Fin q) (Fin k) ℝ) :
    ContinuousLinearMap.adjoint (frameMap A) = frameMap A.transpose := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  unfold frameMap
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_toContinuousLinearMap _).symm

theorem norm_frameMap {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    (c : EuclideanSpace ℝ (Fin k)) : ‖frameMap A c‖ = ‖c‖ := by
  have h : ContinuousLinearMap.adjoint (frameMap A) (frameMap A c) = c := by
    change (ContinuousLinearMap.adjoint (frameMap A)).comp (frameMap A) c = c
    rw [adjoint_frameMap, ← frameMap_mul, hA, frameMap_one]
    rfl
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, h]

def frameProjection (A : Matrix (Fin q) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (frameMap A).comp (frameMap A.transpose)

theorem continuous_frameProjection :
    Continuous (frameProjection : Matrix (Fin q) (Fin k) ℝ → _) :=
  continuous_frameMap.clm_comp (continuous_frameMap.comp continuous_id.matrix_transpose)

theorem frameProjection_mul_self {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1) :
    frameProjection A * frameProjection A = frameProjection A := by
  change ((frameMap A).comp (frameMap A.transpose)).comp
    ((frameMap A).comp (frameMap A.transpose)) = (frameMap A).comp (frameMap A.transpose)
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (frameMap A.transpose),
    ← frameMap_mul A.transpose A, hA, frameMap_one, ContinuousLinearMap.id_comp]

theorem frameProjection_frameMap {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    (c : EuclideanSpace ℝ (Fin k)) : frameProjection A (frameMap A c) = frameMap A c := by
  change frameMap A ((frameMap A.transpose).comp (frameMap A) c) = frameMap A c
  rw [← frameMap_mul, hA, frameMap_one]
  rfl

theorem norm_frameProjection_le {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1) :
    ‖frameProjection A‖ ≤ 1 := by
  have h₁ : ‖frameMap A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by rw [norm_frameMap hA, one_mul]
  have h₂ : ‖frameMap A.transpose‖ ≤ 1 := by
    rw [← adjoint_frameMap, ContinuousLinearMap.adjoint.norm_map]
    exact h₁
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem finrank_range_frameProjection {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1) :
    finrank ℝ (LinearMap.range (frameProjection A).toLinearMap) = k := by
  have h : LinearMap.range (frameProjection A).toLinearMap =
      LinearMap.range (frameMap A).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨frameMap A.transpose v, rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨frameMap A c, frameProjection_frameMap hA c⟩
  have hi : Injective (frameMap A) := fun c d hcd => by
    have h₀ : ‖frameMap A (c - d)‖ = 0 := by rw [map_sub, hcd, sub_self, norm_zero]
    rw [norm_frameMap hA, norm_eq_zero, sub_eq_zero] at h₀
    exact h₀
  rw [h, LinearMap.finrank_range_of_inj (f := (frameMap A).toLinearMap) hi,
    finrank_euclideanSpace_fin]

abbrev ThomFrame (q k : ℕ) := {p : Matrix (Fin q) (Fin k) ℝ × EuclideanSpace ℝ (Fin k) //
  p.1.transpose * p.1 = 1 ∧ ‖p.2‖ ≤ 1}

abbrev Frame (q k : ℕ) := {A : Matrix (Fin q) (Fin k) ℝ // A.transpose * A = 1}

theorem mul_mem_frame {A : Matrix (Fin q) (Fin k) ℝ} (hA : A.transpose * A = 1)
    {g : Matrix (Fin k) (Fin k) ℝ} (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ) :
    (A * g).transpose * (A * g) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA, Matrix.one_mul]
  exact (mem_orthogonalGroup_iff' (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1

instance frameSetoid (q k : ℕ) : Setoid (Frame q k) where
  r A B := ∃ g ∈ specialOrthogonalGroup (Fin k) ℝ, B.1 = A.1 * g
  iseqv := by
    refine ⟨fun A => ⟨1, one_mem _, (Matrix.mul_one _).symm⟩, fun {A B} h => ?_, fun h h' => ?_⟩
    · obtain ⟨g, hg, h⟩ := h
      have hg' := mem_specialOrthogonalGroup_iff.mp hg
      refine ⟨g.transpose, mem_specialOrthogonalGroup_iff.mpr
        ⟨?_, (det_transpose g).trans hg'.2⟩, ?_⟩
      · rw [mem_orthogonalGroup_iff, transpose_transpose]
        exact (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hg'.1
      · rw [h, Matrix.mul_assoc, show g * g.transpose = 1 from
          (mem_orthogonalGroup_iff (Fin k) ℝ).mp hg'.1, Matrix.mul_one]
    · obtain ⟨g, hg, h⟩ := h
      obtain ⟨g', hg', h'⟩ := h'
      exact ⟨g * g', mul_mem hg hg', by rw [h', h, Matrix.mul_assoc]⟩

abbrev OrientedPlane (q k : ℕ) := Quotient (frameSetoid q k)

theorem isOpenQuotientMap_orientedPlane :
    IsOpenQuotientMap (Quotient.mk (frameSetoid q k)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have hq : Topology.IsQuotientMap (Quotient.mk (frameSetoid q k)) := isQuotientMap_quot_mk
  refine hq.isOpen_preimage.mp ?_
  have h : Quotient.mk (frameSetoid q k) ⁻¹' (Quotient.mk (frameSetoid q k) '' U) =
      ⋃ g : specialOrthogonalGroup (Fin k) ℝ,
        (fun A : Frame q k => (⟨A.1 * g.1, mul_mem_frame A.2 g.2⟩ : Frame q k)) ⁻¹' U := by
    ext A
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨B, hB, hBA⟩
      obtain ⟨g, hg, h⟩ := Quotient.exact hBA.symm
      exact ⟨⟨g, hg⟩, by
        convert hB
        exact h.symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, (Quotient.sound (s := frameSetoid q k)
        (show A ≈ ⟨A.1 * g.1, mul_mem_frame A.2 g.2⟩ from ⟨g.1, g.2, rfl⟩)).symm⟩
  rw [h]
  exact isOpen_iUnion fun g => hU.preimage
    ((continuous_subtype_val.matrix_mul continuous_const).subtype_mk _)

def OrientedPlane.projection : OrientedPlane q k →
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  Quotient.lift (fun A => frameProjection A.1) fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    have hg' := (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1
    unfold frameProjection
    rw [h, transpose_mul, frameMap_mul, frameMap_mul, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (frameMap g), ← frameMap_mul g, hg', frameMap_one,
      ContinuousLinearMap.id_comp]

def clampToBall (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) := (max 1 ‖w‖)⁻¹ • w

theorem continuous_clampToBall : Continuous (clampToBall (k := k)) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

theorem norm_clampToBall_le (w : EuclideanSpace ℝ (Fin k)) : ‖clampToBall w‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [clampToBall, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

theorem clampToBall_of_le {w : EuclideanSpace ℝ (Fin k)} (h : ‖w‖ ≤ 1) : clampToBall w = w := by
  rw [clampToBall, max_eq_left h, inv_one, one_smul]

variable {Y : Type}

abbrev ThomRep (q k : ℕ) (Y : Type) := (ThomFrame q k × Y) ⊕ Unit

def ThomRep.IsBase : ThomRep q k Y → Prop
  | .inl p => ‖p.1.1.2‖ = 1
  | .inr _ => True

def ThomRep.SameFrame : ThomRep q k Y → ThomRep q k Y → Prop
  | .inl p, .inl p' => (∃ g ∈ specialOrthogonalGroup (Fin k) ℝ, p'.1.1.1 = p.1.1.1 * g) ∧
      frameMap p'.1.1.1 p'.1.1.2 = frameMap p.1.1.1 p.1.1.2 ∧ p'.2 = p.2
  | .inr _, .inr _ => True
  | _, _ => False

theorem ThomRep.SameFrame.isBase {a b : ThomRep q k Y} (h : a.SameFrame b) : a.IsBase ↔ b.IsBase := by
  rcases a with p | u <;> rcases b with p' | u'
  · have h₁ := norm_frameMap p'.1.2.1 p'.1.1.2
    rw [h.2.1, norm_frameMap p.1.2.1] at h₁
    change ‖p.1.1.2‖ = 1 ↔ ‖p'.1.1.2‖ = 1
    rw [h₁]
  · exact h.elim
  · exact h.elim
  · exact Iff.rfl

theorem ThomRep.SameFrame.refl (a : ThomRep q k Y) : a.SameFrame a := by
  rcases a with p | u
  · exact ⟨⟨1, one_mem _, (Matrix.mul_one _).symm⟩, rfl, rfl⟩
  · trivial

theorem ThomRep.SameFrame.symm {a b : ThomRep q k Y} (h : a.SameFrame b) : b.SameFrame a := by
  rcases a with p | u <;> rcases b with p' | u'
  · obtain ⟨⟨g, hg, hA⟩, hv, hy⟩ := h
    have hg' := mem_specialOrthogonalGroup_iff.mp hg
    refine ⟨⟨g.transpose, mem_specialOrthogonalGroup_iff.mpr
      ⟨?_, (det_transpose g).trans hg'.2⟩, ?_⟩, hv.symm, hy.symm⟩
    · rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hg'.1
    · rw [hA, Matrix.mul_assoc, show g * g.transpose = 1 from
        (mem_orthogonalGroup_iff (Fin k) ℝ).mp hg'.1, Matrix.mul_one]
  · exact h.elim
  · exact h.elim
  · trivial

theorem ThomRep.SameFrame.trans {a b c : ThomRep q k Y} (h : a.SameFrame b) (h' : b.SameFrame c) :
    a.SameFrame c := by
  rcases a with p | u <;> rcases b with p' | u' <;> rcases c with p'' | u''
  all_goals try first | exact h.elim | exact h'.elim | exact True.intro
  obtain ⟨⟨g, hg, hA⟩, hv, hy⟩ := h
  obtain ⟨⟨g', hg', hA'⟩, hv', hy'⟩ := h'
  exact ⟨⟨g * g', mul_mem hg hg', by rw [hA', hA, Matrix.mul_assoc]⟩, hv'.trans hv, hy'.trans hy⟩

instance thomSetoid (q k : ℕ) (Y : Type) : Setoid (ThomRep q k Y) where
  r a b := (a.IsBase ∧ b.IsBase) ∨ a.SameFrame b
  iseqv := by
    refine ⟨fun a => Or.inr (.refl a), fun h => ?_, fun h h' => ?_⟩
    · exact h.imp And.symm ThomRep.SameFrame.symm
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact Or.inl ⟨h.1, h'.2⟩
      · exact Or.inl ⟨h.1, h'.isBase.mp h.2⟩
      · exact Or.inl ⟨h.isBase.mpr h'.1, h'.2⟩
      · exact Or.inr (h.trans h')

abbrev ThomSpace (q k : ℕ) (Y : Type) := Quotient (thomSetoid q k Y)

namespace ThomSpace

variable [TopologicalSpace Y]

def mk (a : ThomRep q k Y) : ThomSpace q k Y := Quotient.mk _ a

def base : ThomSpace q k Y := mk (.inr ())

def repHeight : ThomRep q k Y → ℝ
  | .inl p => ‖p.1.1.2‖
  | .inr _ => 1

omit [TopologicalSpace Y] in
theorem repHeight_eq {a b : ThomRep q k Y} (h : a ≈ b) : repHeight a = repHeight b := by
  rcases h with h | h
  · have h₁ (c : ThomRep q k Y) (hc : c.IsBase) : repHeight c = 1 := by
      rcases c with p | u
      · exact hc
      · rfl
    rw [h₁ a h.1, h₁ b h.2]
  · rcases a with p | u <;> rcases b with p' | u'
    · have h₁ := norm_frameMap p'.1.2.1 p'.1.1.2
      rw [h.2.1, norm_frameMap p.1.2.1] at h₁
      exact h₁
    · exact h.elim
    · exact h.elim
    · rfl

def height : ThomSpace q k Y → ℝ := Quotient.lift repHeight fun _ _ => repHeight_eq

theorem continuous_height : Continuous (height : ThomSpace q k Y → ℝ) := by
  refine Continuous.quotient_lift ?_ _
  refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
  exact ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).norm

def repProjection : ThomRep q k Y →
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)
  | .inl p => frameProjection p.1.1.1
  | .inr _ => 0

def repVector : ThomRep q k Y → EuclideanSpace ℝ (Fin q)
  | .inl p => frameMap p.1.1.1 p.1.1.2
  | .inr _ => 0

def repLabel [Nonempty Y] : ThomRep q k Y → Y
  | .inl p => p.2
  | .inr _ => Classical.ofNonempty

omit [TopologicalSpace Y] in
theorem repProjection_eq {a b : ThomRep q k Y} (h : a.SameFrame b) :
    repProjection a = repProjection b := by
  rcases a with p | u <;> rcases b with p' | u'
  · obtain ⟨⟨g, hg, hA⟩, -, -⟩ := h
    have hg' := (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1
    change frameProjection p.1.1.1 = frameProjection p'.1.1.1
    unfold frameProjection
    rw [hA, transpose_mul, frameMap_mul, frameMap_mul, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (frameMap g), ← frameMap_mul g, hg', frameMap_one,
      ContinuousLinearMap.id_comp]
  · exact h.elim
  · exact h.elim
  · rfl

open Classical in
def projection : ThomSpace q k Y → EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  Quotient.lift (fun a => if a.IsBase then 0 else repProjection a) fun a b h => by
    rcases h with h | h
    · rw [ite_eq_left h.1, ite_eq_left h.2]
    · simp only [h.isBase, repProjection_eq h]

open Classical in
def vector : ThomSpace q k Y → EuclideanSpace ℝ (Fin q) :=
  Quotient.lift (fun a => if a.IsBase then 0 else repVector a) fun a b h => by
    rcases h with h | h
    · rw [ite_eq_left h.1, ite_eq_left h.2]
    · have hv : repVector a = repVector b := by
        rcases a with p | u <;> rcases b with p' | u'
        · exact h.2.1.symm
        · exact h.elim
        · exact h.elim
        · rfl
      simp only [h.isBase, hv]

open Classical in
def label [Nonempty Y] : ThomSpace q k Y → Y :=
  Quotient.lift (fun a => if a.IsBase then Classical.ofNonempty else repLabel a) fun a b h => by
    rcases h with h | h
    · rw [ite_eq_left h.1, ite_eq_left h.2]
    · have hl : repLabel a = repLabel b := by
        rcases a with p | u <;> rcases b with p' | u'
        · exact h.2.2.symm
        · exact h.elim
        · exact h.elim
        · rfl
      simp only [h.isBase, hl]

theorem isOpen_height_lt : IsOpen {t : ThomSpace q k Y | height t < 1} :=
  isOpen_lt continuous_height continuous_const

omit [TopologicalSpace Y] in
theorem not_isBase_of_height_lt {a : ThomRep q k Y} (h : height (mk a) < 1) : ¬ a.IsBase := by
  intro ha
  rcases a with p | u
  · exact absurd (show ‖p.1.1.2‖ < 1 from h) (by rw [show ‖p.1.1.2‖ = 1 from ha]; exact lt_irrefl _)
  · exact lt_irrefl (1 : ℝ) h

theorem continuousOn_of_rep {Z : Type*} [TopologicalSpace Z] (f : ThomSpace q k Y → Z)
    (g : ThomRep q k Y → Z) (hg : Continuous g)
    (h : ∀ a : ThomRep q k Y, ¬ a.IsBase → f (mk a) = g a) :
    ContinuousOn f {t | height t < 1} := by
  have hq : Topology.IsQuotientMap (mk : ThomRep q k Y → ThomSpace q k Y) := isQuotientMap_quot_mk
  refine (hq.continuousOn_isOpen_iff isOpen_height_lt).mpr ?_
  exact hg.continuousOn.congr fun a ha => h a (not_isBase_of_height_lt ha)

theorem continuousOn_projection :
    ContinuousOn (projection : ThomSpace q k Y → _) {t | height t < 1} := by
  classical
  refine continuousOn_of_rep _ repProjection ?_ fun a ha => ite_eq_right ha
  refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
  exact continuous_frameProjection.comp
    ((continuous_fst.comp continuous_subtype_val).comp continuous_fst)

theorem continuousOn_vector :
    ContinuousOn (vector : ThomSpace q k Y → _) {t | height t < 1} := by
  classical
  refine continuousOn_of_rep _ repVector ?_ fun a ha => ite_eq_right ha
  refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
  exact (continuous_frameMap.comp
    ((continuous_fst.comp continuous_subtype_val).comp continuous_fst)).clm_apply
      ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)

theorem continuousOn_label [Nonempty Y] :
    ContinuousOn (label : ThomSpace q k Y → Y) {t | height t < 1} := by
  classical
  refine continuousOn_of_rep _ repLabel ?_ fun a ha => ite_eq_right ha
  exact continuous_sum_dom.mpr ⟨continuous_snd, continuous_const⟩

omit [TopologicalSpace Y] in
theorem data_of_height_lt {t : ThomSpace q k Y} (ht : height t < 1) :
    projection t * projection t = projection t ∧ ‖projection t‖ ≤ 1 ∧
      finrank ℝ (LinearMap.range (projection t).toLinearMap) = k ∧
      projection t (vector t) = vector t ∧ ‖vector t‖ = height t := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change height (mk a) < 1 at ht
  have ha := not_isBase_of_height_lt ht
  have hp : projection (mk a) = repProjection a := ite_eq_right ha
  have hv : vector (mk a) = repVector a := ite_eq_right ha
  change projection (mk a) * projection (mk a) = projection (mk a) ∧ ‖projection (mk a)‖ ≤ 1 ∧
    finrank ℝ (LinearMap.range (projection (mk a)).toLinearMap) = k ∧
    projection (mk a) (vector (mk a)) = vector (mk a) ∧ ‖vector (mk a)‖ = height (mk a)
  rw [hp, hv]
  rcases a with p | u
  · exact ⟨frameProjection_mul_self p.1.2.1, norm_frameProjection_le p.1.2.1,
      finrank_range_frameProjection p.1.2.1, frameProjection_frameMap p.1.2.1 _,
      norm_frameMap p.1.2.1 _⟩
  · exact (ha trivial).elim

def pointRep (A : Frame q k) (v : EuclideanSpace ℝ (Fin q)) (y : Y) : ThomRep q k Y :=
  .inl (⟨(A.1, clampToBall (frameMap A.1.transpose v)), A.2, norm_clampToBall_le _⟩, y)

def point (g : OrientedPlane q k) (v : EuclideanSpace ℝ (Fin q)) (y : Y) : ThomSpace q k Y :=
  Quotient.lift (fun A => mk (pointRep A v y)) (fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    have hg' := (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hg).1
    have hmul : (frameMap B.1).comp (frameMap B.1.transpose) =
        (frameMap A.1).comp (frameMap A.1.transpose) := by
      rw [h, transpose_mul, frameMap_mul, frameMap_mul, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (frameMap g), ← frameMap_mul g, hg', frameMap_one,
        ContinuousLinearMap.id_comp]
    have hn (C : Frame q k) : ‖frameMap C.1.transpose v‖ =
        ‖(frameMap C.1).comp (frameMap C.1.transpose) v‖ := (norm_frameMap C.2 _).symm
    have hnorm : ‖frameMap B.1.transpose v‖ = ‖frameMap A.1.transpose v‖ := by
      rw [hn B, hn A, hmul]
    refine Quotient.sound (Or.inr ⟨⟨g, hg, h⟩, ?_, rfl⟩)
    change frameMap B.1 (clampToBall (frameMap B.1.transpose v)) =
      frameMap A.1 (clampToBall (frameMap A.1.transpose v))
    unfold clampToBall
    rw [hnorm, map_smul, map_smul]
    exact congrArg _ (DFunLike.congr_fun hmul v)) g

theorem continuous_pointRep : Continuous fun p : Frame q k × EuclideanSpace ℝ (Fin q) × Y =>
    pointRep p.1 p.2.1 p.2.2 := by
  have hA : Continuous fun p : Frame q k × EuclideanSpace ℝ (Fin q) × Y => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous fun p : Frame q k × EuclideanSpace ℝ (Fin q) × Y =>
      clampToBall (frameMap p.1.1.transpose p.2.1) :=
    continuous_clampToBall.comp ((continuous_frameMap.comp hA.matrix_transpose).clm_apply
      (continuous_fst.comp continuous_snd))
  have hf : Continuous fun p : Frame q k × EuclideanSpace ℝ (Fin q) × Y =>
      (⟨(p.1.1, clampToBall (frameMap p.1.1.transpose p.2.1)), p.1.2, norm_clampToBall_le _⟩ :
        ThomFrame q k) :=
    Continuous.subtype_mk (hA.prodMk hc) _
  exact continuous_inl.comp (hf.prodMk (continuous_snd.comp continuous_snd))

theorem continuous_point_uncurry : Continuous fun p : OrientedPlane q k ×
    EuclideanSpace ℝ (Fin q) × Y => point p.1 p.2.1 p.2.2 := by
  have hq : Topology.IsQuotientMap (Prod.map (Quotient.mk (frameSetoid q k))
      (id : EuclideanSpace ℝ (Fin q) × Y → EuclideanSpace ℝ (Fin q) × Y)) :=
    (isOpenQuotientMap_orientedPlane.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hm : Continuous (mk : ThomRep q k Y → ThomSpace q k Y) := continuous_quot_mk
  exact hq.continuous_iff.mpr (hm.comp continuous_pointRep)

attribute [local irreducible] point in
theorem continuous_point {Z : Type*} [TopologicalSpace Z] {g : Z → OrientedPlane q k}
    {v : Z → EuclideanSpace ℝ (Fin q)} {y : Z → Y} (hg : Continuous g) (hv : Continuous v)
    (hy : Continuous y) : Continuous fun z => point (g z) (v z) (y z) :=
  continuous_point_uncurry.comp (hg.prodMk (hv.prodMk hy))

omit [TopologicalSpace Y] in
theorem projection_mk_of_not_isBase {a : ThomRep q k Y} (h : ¬ a.IsBase) :
    projection (mk a) = repProjection a := by
  classical
  exact ite_eq_right h

omit [TopologicalSpace Y] in
theorem vector_mk_of_not_isBase {a : ThomRep q k Y} (h : ¬ a.IsBase) :
    vector (mk a) = repVector a := by
  classical
  exact ite_eq_right h

omit [TopologicalSpace Y] in
theorem label_mk_of_not_isBase [Nonempty Y] {a : ThomRep q k Y} (h : ¬ a.IsBase) :
    label (mk a) = repLabel a := by
  classical
  exact ite_eq_right h

omit [TopologicalSpace Y] in
theorem mk_eq_base {a : ThomRep q k Y} (h : a.IsBase) : mk a = base :=
  Quotient.sound (Or.inl ⟨h, trivial⟩)

theorem norm_clampToBall_frameMap {A : Frame q k} {v : EuclideanSpace ℝ (Fin q)}
    (hv : frameProjection A.1 v = v) (hn : ‖v‖ ≤ 1) :
    clampToBall (frameMap A.1.transpose v) = frameMap A.1.transpose v ∧
      ‖frameMap A.1.transpose v‖ = ‖v‖ := by
  have hw : ‖frameMap A.1.transpose v‖ = ‖v‖ := by
    rw [← norm_frameMap A.2 (frameMap A.1.transpose v)]
    exact congrArg _ hv
  exact ⟨clampToBall_of_le (hw.trans_le hn), hw⟩

omit [TopologicalSpace Y] in
theorem exists_point {g : OrientedPlane q k} {v : EuclideanSpace ℝ (Fin q)}
    (hv : g.projection v = v) (hn : ‖v‖ ≤ 1) (y : Y) :
    height (point g v y) = ‖v‖ ∧ (‖v‖ = 1 → point g v y = base) ∧
      (‖v‖ < 1 → projection (point g v y) = g.projection ∧ vector (point g v y) = v) ∧
      ∀ [Nonempty Y], ‖v‖ < 1 → label (point g v y) = y := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  change frameProjection A.1 v = v at hv
  obtain ⟨hc, hw⟩ := norm_clampToBall_frameMap hv hn
  have he : point (Quotient.mk _ A) v y = mk (pointRep A v y) := rfl
  have hr : ‖(clampToBall (frameMap A.1.transpose v))‖ = ‖v‖ := (congrArg norm hc).trans hw
  rw [he]
  refine ⟨hr, fun h => mk_eq_base (hr.trans h), fun h => ?_, fun h => ?_⟩
  · have hb : ¬ (pointRep A v y).IsBase := fun hb => h.ne (hr.symm.trans hb)
    refine ⟨projection_mk_of_not_isBase hb, (vector_mk_of_not_isBase hb).trans ?_⟩
    change frameMap A.1 (clampToBall (frameMap A.1.transpose v)) = v
    rw [hc]
    exact hv
  · have hb : ¬ (pointRep A v y).IsBase := fun hb => h.ne (hr.symm.trans hb)
    exact label_mk_of_not_isBase hb

def repPlane : ThomRep q k Y → Option (OrientedPlane q k)
  | .inl p => some (Quotient.mk _ (⟨p.1.1.1, p.1.2.1⟩ : Frame q k))
  | .inr _ => none

open Classical in
def plane? : ThomSpace q k Y → Option (OrientedPlane q k) :=
  Quotient.lift (fun a => if a.IsBase then none else repPlane a) fun a b h => by
    rcases h with h | h
    · exact (ite_eq_left h.1).trans (ite_eq_left h.2).symm
    · have hp : repPlane a = repPlane b := by
        rcases a with p | u <;> rcases b with p' | u'
        · obtain ⟨g, hg, hA⟩ := h.1
          exact congrArg some (Quotient.sound (s := frameSetoid q k)
            (show (⟨p.1.1.1, p.1.2.1⟩ : Frame q k) ≈ ⟨p'.1.1.1, p'.1.2.1⟩ from ⟨g, hg, hA⟩))
        · exact h.elim
        · exact h.elim
        · rfl
      simp only [h.isBase, hp]

omit [TopologicalSpace Y] in
theorem plane?_mk_of_not_isBase {a : ThomRep q k Y} (h : ¬ a.IsBase) :
    plane? (mk a) = repPlane a := by
  classical
  exact ite_eq_right h

omit [TopologicalSpace Y] in
theorem isSome_plane? {t : ThomSpace q k Y} (ht : height t < 1) : (plane? t).isSome := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change height (mk a) < 1 at ht
  have ha := not_isBase_of_height_lt ht
  change (plane? (mk a)).isSome
  rw [plane?_mk_of_not_isBase ha]
  rcases a with p | u
  · rfl
  · exact (ha trivial).elim

def plane (t : {t : ThomSpace q k Y // height t < 1}) : OrientedPlane q k :=
  (plane? t.1).get (isSome_plane? t.2)

omit [TopologicalSpace Y] in
theorem plane_eq_of_eq_some {t : {t : ThomSpace q k Y // height t < 1}} {g : OrientedPlane q k}
    (h : plane? t.1 = some g) : plane t = g :=
  Option.get_of_eq_some _ h

omit [TopologicalSpace Y] in
theorem projection_plane (t : {t : ThomSpace q k Y // height t < 1}) :
    (plane t).projection = projection t.1 := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change height (mk a) < 1 at ht
  have ha := not_isBase_of_height_lt ht
  change (plane ⟨mk a, ht⟩).projection = projection (mk a)
  rw [projection_mk_of_not_isBase ha]
  rcases a with p | u
  · rw [plane_eq_of_eq_some (g := Quotient.mk _ (⟨p.1.1.1, p.1.2.1⟩ : Frame q k))
      (plane?_mk_of_not_isBase ha)]
    rfl
  · exact (ha trivial).elim

theorem continuous_plane :
    Continuous (plane : {t : ThomSpace q k Y // height t < 1} → OrientedPlane q k) := by
  rcases isEmpty_or_nonempty (OrientedPlane q k) with he | ⟨⟨g₀⟩⟩
  · exact continuous_of_const fun t => (he.false (plane t)).elim
  have hq : Topology.IsQuotientMap (mk : ThomRep q k Y → ThomSpace q k Y) := isQuotientMap_quot_mk
  refine (hq.restrictPreimage_isOpen isOpen_height_lt).continuous_iff.mpr ?_
  let g : ThomRep q k Y → OrientedPlane q k :=
    Sum.elim (fun p => Quotient.mk _ (⟨p.1.1.1, p.1.2.1⟩ : Frame q k)) fun _ => g₀
  have hg : Continuous g := by
    refine continuous_sum_dom.mpr ⟨?_, continuous_const⟩
    exact continuous_quotient_mk'.comp
      (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).subtype_mk _)
  refine (hg.comp continuous_subtype_val).congr fun a => ?_
  obtain ⟨a, ha⟩ := a
  change height (mk a) < 1 at ha
  have hb := not_isBase_of_height_lt ha
  symm
  refine plane_eq_of_eq_some ((plane?_mk_of_not_isBase hb).trans ?_)
  rcases a with p | u
  · rfl
  · exact (hb trivial).elim

omit [TopologicalSpace Y] in
theorem plane_point {g : OrientedPlane q k} {v : EuclideanSpace ℝ (Fin q)}
    (hv : g.projection v = v) (y : Y) (h : height (point g v y) < 1) :
    plane ⟨point g v y, h⟩ = g := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep g
  change height (mk (pointRep A v y)) < 1 at h
  exact plane_eq_of_eq_some (plane?_mk_of_not_isBase (not_isBase_of_height_lt h))

end ThomSpace

end Novikov
