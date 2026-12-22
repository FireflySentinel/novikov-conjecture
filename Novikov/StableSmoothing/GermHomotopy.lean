module

public import Novikov.StableSmoothing.TopModOBasic

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology Convexity Matrix
open scoped Simplicial unitInterval

namespace Novikov.StableSmoothing

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C] {d : ℕ}

def orthGerms (B : Type) [TopologicalSpace B] (d : ℕ) : Subgroup (FiberGerm B (Fin d → ℝ)) :=
  ((FiberGerm.fromFiberHomeomorphism B (Fin d → ℝ)).comp
    (orthogonalFiberHomeomorphismGroup B d).subtype).range

theorem orthogonalGerms_eq (d : ℕ) (n : SimplexCategory) :
    orthogonalGerms d n = orthGerms (SimplexWeight n) d :=
  rfl

theorem changeBase_mem_orthGerms (f : C(C,B)) {g : FiberGerm B (Fin d → ℝ)} (hg : g ∈ orthGerms B d) :
    FiberGerm.changeBase f g ∈ orthGerms C d := by
  obtain ⟨e,rfl⟩ := hg
  refine ⟨OrthogonalFiberHomeomorphism.changeBase f e,?_⟩
  exact DFunLike.congr_fun (FiberGerm.fromFiberHomeomorphism_changeBase f) e.val

def matrixFiberHomeomorphism (A : C(B, Matrix (Fin d) (Fin d) ℝ))
    (hA : ∀ p, A p ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    OrthogonalFiberHomeomorphism B d := by
  have h₁ (p) : (A p)ᵀ * A p = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hA p)
  have h₂ (p) : A p * (A p)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hA p)
  let φ : B × (Fin d → ℝ) ≃ₜ B × (Fin d → ℝ) :=
    { toFun := fun z => (z.1,A z.1 *ᵥ z.2)
      invFun := fun z => (z.1,(A z.1)ᵀ *ᵥ z.2)
      left_inv := fun z => Prod.ext rfl (by
        change (A z.1)ᵀ *ᵥ (A z.1 *ᵥ z.2) = z.2
        rw [mulVec_mulVec,h₁,one_mulVec])
      right_inv := fun z => Prod.ext rfl (by
        change A z.1 *ᵥ ((A z.1)ᵀ *ᵥ z.2) = z.2
        rw [mulVec_mulVec,h₂,one_mulVec])
      continuous_toFun := continuous_fst.prodMk
        ((A.continuous.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (((A.continuous.comp continuous_fst).matrix_transpose).matrix_mulVec continuous_snd) }
  refine ⟨⟨φ,fun _ => rfl,fun p => Prod.ext rfl (by
    change A p *ᵥ 0 = 0
    exact mulVec_zero _)⟩,fun p u v => ?_⟩
  change (A p *ᵥ u) ⬝ᵥ (A p *ᵥ v) = u ⬝ᵥ v
  rw [dotProduct_mulVec,vecMul_mulVec,h₁,vecMul_one]

theorem mem_orthGerms_iff (e : FiberGermRepresentative B (Fin d → ℝ)) :
    FiberGerm.mk e ∈ orthGerms B d ↔ ∃ A : C(B, Matrix (Fin d) (Fin d) ℝ),
      (∀ p, A p ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
      ∀ᶠ z in zeroSectionNeighborhoods B (Fin d → ℝ), e.coordinates z = (z.1,A z.1 *ᵥ z.2) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨⟨OrthogonalFiberHomeomorphism.fiberMatrix f,
      OrthogonalFiberHomeomorphism.fiberMatrix_continuous f⟩,
      OrthogonalFiberHomeomorphism.fiberMatrix_mem_orthogonalGroup f,?_⟩
    have h := (FiberGerm.mk_eq_iff _ _).mp hf
    filter_upwards [h] with z hz
    refine hz.symm.trans ?_
    refine Prod.ext (FiberHomeomorphism.fst_apply f.val z) ?_
    change FiberHomeomorphism.fiberMap f.val z.1 z.2 =
      OrthogonalFiberHomeomorphism.fiberMatrix f z.1 *ᵥ z.2
    exact (LinearMap.toMatrix'_mulVec
      (OrthogonalFiberHomeomorphism.fiberLinearEquiv f z.1).toLinearMap z.2).symm
  · rintro ⟨A,hA,h⟩
    refine ⟨matrixFiberHomeomorphism A hA,(FiberGerm.mk_eq_iff _ _).mpr ?_⟩
    filter_upwards [h] with z hz
    change (z.1,A z.1 *ᵥ z.2) = e.coordinates z
    exact hz.symm

theorem eventually_slice (f : C(C,B))
    {P : B × (Fin d → ℝ) → Prop} (h : ∀ᶠ z in zeroSectionNeighborhoods B (Fin d → ℝ), P z) :
    ∀ᶠ z in zeroSectionNeighborhoods C (Fin d → ℝ), P (f z.1,z.2) := by
  refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
  have h0 : z.2 = 0 := hz.2
  have h1 : ∀ᶠ w in 𝓝 (f z.1,(0 : Fin d → ℝ)), P w :=
    eventually_nhdsSet_iff_forall.mp h _ ⟨mem_univ _,rfl⟩
  have hc : Continuous fun w : C × (Fin d → ℝ) => (f w.1,w.2) :=
    (f.continuous.comp continuous_fst).prodMk continuous_snd
  exact (hc.tendsto' z (f z.1,0) (by rw [h0])).eventually h1

theorem eventually_at {P : B × (Fin d → ℝ) → Prop}
    (h : ∀ᶠ z in zeroSectionNeighborhoods B (Fin d → ℝ), P z) (p : B) :
    ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), P z :=
  eventually_nhdsSet_iff_forall.mp h _ ⟨mem_univ _,rfl⟩

theorem germ_injective_of_points {g : FiberGerm B (Fin d → ℝ)} {ι : Type} [Finite ι]
    (S : ι → Set B) (hS : ∀ i, IsClosed (S i)) (hcov : ∀ p, ∃ i, p ∈ S i)
    (h : ∀ i, FiberGerm.changeBase (⟨Subtype.val,continuous_subtype_val⟩ : C(S i,B)) g ∈
      orthGerms (S i) d) : g ∈ orthGerms B d := by
  induction g using Quotient.inductionOn with | _ e =>
  change FiberGerm.mk e ∈ orthGerms B d
  have h' (i : ι) := (mem_orthGerms_iff (FiberGermRepresentative.changeBase
    (⟨Subtype.val,continuous_subtype_val⟩ : C(S i,B)) e)).mp (h i)
  choose A hA hAe using h'
  choose idx hidx using hcov
  have hpt (i : ι) (p : S i) : ∀ᶠ v in 𝓝 (0 : Fin d → ℝ),
      (e.coordinates ((p : B),v)).2 = A i p *ᵥ v := by
    have h1 := eventually_at (hAe i) p
    have h2 : Tendsto (fun v : Fin d → ℝ => (p,v)) (𝓝 0) (𝓝 (p,(0 : Fin d → ℝ))) :=
      (Continuous.prodMk_right p).tendsto 0
    filter_upwards [h2.eventually h1] with v hv
    exact congrArg Prod.snd hv
  have huniq (M N : Matrix (Fin d) (Fin d) ℝ) (hMN : ∀ᶠ v in 𝓝 (0 : Fin d → ℝ), M *ᵥ v = N *ᵥ v) :
      M = N := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have h1 : Tendsto (fun r : ℝ => r • v) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨r,hr,hr0⟩ := ((h1.eventually hMN).and self_mem_nhdsWithin).exists
    rw [mulVec_smul,mulVec_smul] at hr
    exact smul_right_injective _ hr0 hr
  have hcons (i : ι) (p : S i) : A (idx p) ⟨p,hidx p⟩ = A i p := by
    refine huniq _ _ ?_
    filter_upwards [hpt (idx p) ⟨p,hidx p⟩,hpt i p] with v h1 h2
    exact h1.symm.trans h2
  let A' : B → Matrix (Fin d) (Fin d) ℝ := fun p => A (idx p) ⟨p,hidx p⟩
  have hA' : Continuous A' := by
    refine (locallyFinite_of_finite S).continuous (iUnion_eq_univ_iff.mpr fun p =>
      ⟨idx p,hidx p⟩) hS fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have : (S i).domRestrict A' = A i := funext fun p => hcons i p
    rw [this]
    exact (A i).continuous
  refine (mem_orthGerms_iff e).mpr ⟨⟨A',hA'⟩,fun p => hA (idx p) _,?_⟩
  refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
  obtain ⟨p,v⟩ := z
  obtain rfl : v = 0 := hz.2
  have h1 (i : ι) : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), ∀ h : z.1 ∈ S i,
      e.coordinates z = (z.1,A i ⟨z.1,h⟩ *ᵥ z.2) := by
    by_cases hp : p ∈ S i
    · have h2 := eventually_at (hAe i) ⟨p,hp⟩
      have h3 : IsInducing (Prod.map (Subtype.val : S i → B) (id : (Fin d → ℝ) → _)) :=
        IsInducing.subtypeVal.prodMap IsInducing.id
      rw [h3.nhds_eq_comap,eventually_comap] at h2
      filter_upwards [h2,e.coordinates.open_source.mem_nhds (e.zero_mem p)] with z hz hsrc h
      have h4 := hz (⟨z.1,h⟩,z.2) rfl
      have h5 : (e.coordinates z).2 = A i ⟨z.1,h⟩ *ᵥ z.2 := by
        have h6 := congrArg Prod.snd h4
        exact h6
      exact Prod.ext (e.projection_eq z hsrc) h5
    · have : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), z.1 ∉ S i :=
        continuous_fst.continuousAt.eventually ((hS i).isOpen_compl.mem_nhds (show p ∈ (S i)ᶜ from hp))
      filter_upwards [this] with z hz h
      exact absurd h hz
  filter_upwards [eventually_all.mpr h1] with z hz
  exact hz (idx z.1) (hidx z.1)

theorem continuous_simplexWeight (k : ℕ) (i : Fin (k+1)) :
    Continuous fun p : SimplexWeight ⦋k⦌ => p.weights i :=
  (continuous_apply i).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous

def faceSet (k : ℕ) (i : Fin (k+1)) : Set (SimplexWeight ⦋k⦌) := {p | p.weights i = 0}

theorem isClosed_faceSet (k : ℕ) (i : Fin (k+1)) : IsClosed (faceSet k i) :=
  isClosed_eq (continuous_simplexWeight k i) continuous_const

def prismBase (k : ℕ) : Set (I × SimplexWeight ⦋k⦌) := {z | z.1 = 0 ∨ ∃ i, z.2 ∈ faceSet k i}

theorem exists_prismRetraction (k : ℕ) :
    ∃ r : C(I × SimplexWeight ⦋k⦌, prismBase k), ∀ z : prismBase k, r z.1 = z := by
  let w (p : SimplexWeight ⦋k⦌) : Fin (k+1) → ℝ := fun i => p.weights i
  have hw : Continuous w := continuous_pi fun i => continuous_simplexWeight k i
  have hw0 (p : SimplexWeight ⦋k⦌) (i : Fin (k+1)) : 0 ≤ w p i := p.nonneg i
  have hw1 (p : SimplexWeight ⦋k⦌) : ∑ i, w p i = 1 := by
    have h := p.total
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h
  let m (p : SimplexWeight ⦋k⦌) : ℝ := Finset.univ.inf' Finset.univ_nonempty (w p)
  have hm : Continuous m :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => (continuous_apply i).comp hw
  have hm0 (p) : 0 ≤ m p := Finset.le_inf' _ _ fun i _ => hw0 p i
  have hmle (p) (i) : m p ≤ w p i := Finset.inf'_le _ (Finset.mem_univ i)
  let n : ℝ := (k:ℝ)+1
  have hn : 0 < n := by positivity
  let D (z : I × SimplexWeight ⦋k⦌) : ℝ := max (2 - (z.1:ℝ)) (2 * (1 - n * m z.2))
  have hD (z) : 0 < D z := lt_of_lt_of_le (by linarith [z.1.2.2]) (le_max_left _ _)
  have hDc : Continuous D :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (hm.comp continuous_snd))))
  let L (z : I × SimplexWeight ⦋k⦌) : ℝ := 2 / D z
  have hL0 (z) : 0 < L z := div_pos two_pos (hD z)
  have hLc : Continuous L := continuous_const.div hDc fun z => (hD z).ne'
  have hLs (z) : L z * (2 - (z.1:ℝ)) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hD z)]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
  have hLm (z) : L z * (1 - n * m z.2) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hD z),one_mul]
    exact le_max_right _ _
  have hL1 (z) : 1 ≤ L z := by
    rw [le_div_iff₀ (hD z),one_mul]
    refine max_le (by linarith [z.1.2.1]) ?_
    have := mul_nonneg hn.le (hm0 z.2)
    linarith
  have hs (z) : 2 + L z * ((z.1:ℝ) - 2) ∈ I := by
    have h1 := hLs z
    have h2 := mul_le_mul_of_nonneg_right (hL1 z) (show 0 ≤ 2 - (z.1:ℝ) by linarith [z.1.2.2])
    rw [one_mul] at h2
    have h3 : L z * ((z.1:ℝ) - 2) = -(L z * (2 - (z.1:ℝ))) := by ring
    have h4 := z.1.2.2
    rw [h3]
    exact ⟨by linarith,by linarith⟩
  let q (z : I × SimplexWeight ⦋k⦌) : Fin (k+1) → ℝ := fun i => n⁻¹ + L z * (w z.2 i - n⁻¹)
  have hq0 (z) (i) : 0 ≤ q z i := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hmle z.2 i) n⁻¹) (hL0 z).le
    have h2 := mul_le_mul_of_nonneg_right (hLm z) (inv_nonneg.mpr hn.le)
    have h3 : L z * (1 - n * m z.2) * n⁻¹ = -(L z * (m z.2 - n⁻¹)) := by
      field_simp
      ring
    rw [h3,one_mul] at h2
    change 0 ≤ n⁻¹ + L z * (w z.2 i - n⁻¹)
    linarith
  have hq1 (z) : ∑ i, q z i = 1 := by
    have hc : ∑ _i : Fin (k+1), n⁻¹ = 1 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hn.ne'
    simp only [q,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hw1,hc]
    ring
  let P (z : I × SimplexWeight ⦋k⦌) : SimplexWeight ⦋k⦌ :=
    ⟨Finsupp.equivFunOnFinite.symm (q z),fun i => hq0 z i,by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hq1 z⟩
  have hP : Continuous P := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous_iff.mpr ?_
    refine continuous_pi fun i => ?_
    exact continuous_const.add (hLc.mul (((continuous_apply i).comp
      (hw.comp continuous_snd)).sub continuous_const))
  have hmem (z) : ((⟨_,hs z⟩ : I),P z) ∈ prismBase k := by
    rcases le_total (2 * (1 - n * m z.2)) (2 - (z.1:ℝ)) with h | h
    · left
      apply Subtype.ext
      change 2 + L z * ((z.1:ℝ) - 2) = 0
      have h1 : L z = 2 / (2 - (z.1:ℝ)) := by
        change 2 / D z = _
        rw [show D z = 2 - (z.1:ℝ) from max_eq_left h]
      have h2 : (0:ℝ) < 2 - (z.1:ℝ) := by linarith [z.1.2.2]
      rw [h1]
      field_simp
      ring
    · right
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (w z.2)
      refine ⟨i,?_⟩
      change n⁻¹ + L z * (w z.2 i - n⁻¹) = 0
      have h1 : L z = 2 / (2 * (1 - n * m z.2)) := by
        change 2 / D z = _
        rw [show D z = 2 * (1 - n * m z.2) from max_eq_right h]
      have h2 : (0:ℝ) < 1 - n * m z.2 := by
        have : (0:ℝ) < 2 - (z.1:ℝ) := by linarith [z.1.2.2]
        linarith
      have h3 : w z.2 i = m z.2 := hi.symm
      rw [h3,h1]
      field_simp
      ring
  refine ⟨⟨fun z => ⟨_,hmem z⟩,?_⟩,fun z => ?_⟩
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ hP) _
    exact Continuous.subtype_mk (continuous_const.add (hLc.mul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))) _
  · have h1 : L z.1 = 1 := by
      change 2 / D z.1 = 1
      rw [div_eq_one_iff_eq (hD z.1).ne']
      rcases z.2 with h | ⟨i,hi⟩
      · have : D z.1 = 2 := by
          change max _ _ = _
          rw [h]
          have := mul_nonneg hn.le (hm0 z.1.2)
          rw [max_eq_left (by simp; linarith)]
          simp
        exact this.symm
      · have h0 : m z.1.2 = 0 := le_antisymm ((hmle _ i).trans_eq hi) (hm0 _)
        have : D z.1 = 2 := by
          change max _ _ = _
          rw [h0,mul_zero,sub_zero,mul_one,max_eq_right (by linarith [z.1.1.2.1])]
        exact this.symm
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) ?_
    · change 2 + L z.1 * ((z.1.1:ℝ) - 2) = z.1.1
      rw [h1]
      ring
    · change P z.1 = z.1.2
      apply StdSimplex.ext
      refine Finsupp.ext fun i => ?_
      change n⁻¹ + L z.1 * (w z.1.2 i - n⁻¹) = w z.1.2 i
      rw [h1]
      ring

theorem changeBase_changeBase {D : Type} [TopologicalSpace D] (f : C(C,B)) (g : C(D,C))
    (h : FiberGerm B (Fin d → ℝ)) :
    FiberGerm.changeBase g (FiberGerm.changeBase f h) = FiberGerm.changeBase (f.comp g) h :=
  (DFunLike.congr_fun (FiberGerm.changeBase_comp f g) h).symm

theorem mem_orthGerms_of_isEmpty [IsEmpty B] (g : FiberGerm B (Fin d → ℝ)) : g ∈ orthGerms B d := by
  induction g using Quotient.inductionOn with | _ e =>
  change FiberGerm.mk e ∈ orthGerms B d
  have : FiberGerm.mk e = 1 := (FiberGerm.mk_eq_iff _ _).mpr
    (eventually_nhdsSet_iff_forall.mpr fun z _ => (IsEmpty.false z.1).elim)
  rw [this]
  exact one_mem _

theorem sphere_face_mem_orthGerms {k : ℕ} (x : TopModOSphere d k) (i : Fin (k+1)) :
    FiberGerm.changeBase (⟨Subtype.val,continuous_subtype_val⟩ : C(faceSet k i,SimplexWeight ⦋k⦌))
      x.val ∈ orthGerms (faceSet k i) d := by
  cases k with
  | zero =>
    have : IsEmpty (faceSet 0 i) := by
      refine ⟨fun p => ?_⟩
      have h := p.1.total
      rw [Finsupp.sum_fintype _ _ fun _ => rfl,Fin.sum_univ_one,
        show (0 : Fin 1) = i from Subsingleton.elim _ _,show p.1.weights i = 0 from p.2] at h
      exact zero_ne_one h
    exact mem_orthGerms_of_isEmpty _
  | succ m =>
    let q (p : faceSet (m+1) i) : Fin (m+1) → ℝ := fun l => p.1.weights (i.succAbove l)
    have hq1 (p : faceSet (m+1) i) : ∑ l, q p l = 1 := by
      have h := p.1.total
      rw [Finsupp.sum_fintype _ _ fun _ => rfl,Fin.sum_univ_succAbove _ i,
        show p.1.weights i = 0 from p.2,zero_add] at h
      exact h
    let g : C(faceSet (m+1) i,SimplexWeight ⦋m⦌) :=
      ⟨fun p => ⟨Finsupp.equivFunOnFinite.symm (q p),fun l => p.1.nonneg _,by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact hq1 p⟩,by
        refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m+1))).continuous_iff.mpr ?_
        exact continuous_pi fun l =>
          (continuous_simplexWeight (m+1) (i.succAbove l)).comp continuous_subtype_val⟩
    have hg : (simplexWeightsMap (SimplexCategory.δ i)).comp g =
        ⟨Subtype.val,continuous_subtype_val⟩ := by
      refine ContinuousMap.ext fun p => StdSimplex.ext (Finsupp.ext fun j => ?_)
      change Finsupp.mapDomain i.succAbove (g p).weights j = p.1.weights j
      by_cases h : j = i
      · subst h
        rw [show p.1.weights j = 0 from p.2]
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨l,hl⟩ => Fin.succAbove_ne j l hl
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
        rw [Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
        rfl
    rw [←hg,←changeBase_changeBase]
    exact changeBase_mem_orthGerms g (x.2 m (SimplexCategory.δ i) (Nat.lt_succ_self m))

section Collapse

variable {k : ℕ}

def collapseProjection (k : ℕ) : C(SimplexWeight ⦋k+1⦌,SimplexWeight ⦋k⦌) :=
  simplexWeightsMap (SimplexCategory.σ (Fin.last k))

def collapseTime (t : SimplexWeight ⦋k+1⦌) : I :=
  ⟨t.weights (Fin.last k).castSucc / (t.weights (Fin.last k).castSucc + t.weights (Fin.last (k+1))),
    div_nonneg (t.nonneg _) (add_nonneg (t.nonneg _) (t.nonneg _)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (t.nonneg _)) (add_nonneg (t.nonneg _) (t.nonneg _))⟩

def prismBoundary (k : ℕ) : Set (SimplexWeight ⦋k⦌) := ⋃ i, faceSet k i

def collapseMap (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    (z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ) :=
  (z.1,(e.coordinates ((collapseTime z.1,collapseProjection k z.1),z.2)).2)

def collapseDomain (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ)) :
    Set (SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) :=
  {z | ∀ s : I, ((s,collapseProjection k z.1),z.2) ∈ e.coordinates.source ∧
    (collapseProjection k z.1 ∈ prismBoundary k →
      (e.coordinates ((s,collapseProjection k z.1),z.2)).2 =
        (e.coordinates ((0,collapseProjection k z.1),z.2)).2)}

def IsConstantOnFaces (g : FiberGerm (I × SimplexWeight ⦋k⦌) (Fin d → ℝ)) : Prop :=
  ∀ i : Fin (k+1),
    FiberGerm.changeBase (⟨fun z => (z.1,z.2.1),
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
        C(I × faceSet k i,I × SimplexWeight ⦋k⦌)) g =
      FiberGerm.changeBase (⟨fun z => (0,z.2.1),
        continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
        C(I × faceSet k i,I × SimplexWeight ⦋k⦌)) g

theorem eventually_collapseDomain (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    (he : IsConstantOnFaces (FiberGerm.mk e)) (t₀ : SimplexWeight ⦋k+1⦌) :
    ∀ᶠ z in 𝓝 (t₀,(0 : Fin d → ℝ)), z ∈ collapseDomain e := by
  let p₀ := collapseProjection k t₀
  have key : ∀ s : I, ∀ᶠ w in 𝓝 ((s,p₀),(0 : Fin d → ℝ)),
      w ∈ e.coordinates.source ∧ (w.1.2 ∈ prismBoundary k →
        (e.coordinates w).2 = (e.coordinates ((0,w.1.2),w.2)).2) := by
    intro s
    refine (e.coordinates.open_source.eventually_mem (e.zero_mem (s,p₀))).and ?_
    have h (i : Fin (k+1)) : ∀ᶠ w in 𝓝 ((s,p₀),(0 : Fin d → ℝ)), w.1.2 ∈ faceSet k i →
        (e.coordinates w).2 = (e.coordinates ((0,w.1.2),w.2)).2 := by
      by_cases hp : p₀ ∈ faceSet k i
      · have h1 := eventually_at ((FiberGerm.mk_eq_iff _ _).mp (he i)) (s,⟨p₀,hp⟩)
        have h2 : IsInducing (Prod.map (Prod.map (id : I → I)
            (Subtype.val : faceSet k i → SimplexWeight ⦋k⦌)) (id : (Fin d → ℝ) → _)) :=
          (IsInducing.id.prodMap IsInducing.subtypeVal).prodMap IsInducing.id
        rw [h2.nhds_eq_comap,eventually_comap] at h1
        filter_upwards [h1] with w hw hi
        have h3 := congrArg Prod.snd (hw ((w.1.1,⟨w.1.2,hi⟩),w.2) rfl)
        exact h3
      · have h2 : Tendsto (fun w : (I × SimplexWeight ⦋k⦌) × (Fin d → ℝ) => w.1.2)
            (𝓝 ((s,p₀),(0 : Fin d → ℝ))) (𝓝 p₀) :=
          (continuous_snd.comp continuous_fst).tendsto _
        have : ∀ᶠ w in 𝓝 ((s,p₀),(0 : Fin d → ℝ)), w.1.2 ∉ faceSet k i :=
          h2.eventually ((isClosed_faceSet k i).isOpen_compl.mem_nhds
            (show p₀ ∈ (faceSet k i)ᶜ from hp))
        filter_upwards [this] with w hw hi
        exact absurd hi hw
    filter_upwards [eventually_all.mpr h] with w hw hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact hw i hi
  have hc : Continuous fun w : (SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) × I =>
      ((w.2,collapseProjection k w.1.1),w.1.2) :=
    (continuous_snd.prodMk ((collapseProjection k).continuous.comp
      (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (t₀,(0 : Fin d → ℝ)))
    (P := fun z s => ((s,collapseProjection k z.1),z.2) ∈ e.coordinates.source ∧
      (collapseProjection k z.1 ∈ prismBoundary k →
        (e.coordinates ((s,collapseProjection k z.1),z.2)).2 =
          (e.coordinates ((0,collapseProjection k z.1),z.2)).2))
    (fun s _ => (hc.tendsto ((t₀,0),s)).eventually (key s))
  filter_upwards [h] with z hz s
  exact hz s (mem_univ _)

theorem collapseProjection_mem_boundary {t : SimplexWeight ⦋k+1⦌}
    (h : t.weights (Fin.last k).castSucc + t.weights (Fin.last (k+1)) = 0) :
    collapseProjection k t ∈ prismBoundary k := by
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (t.nonneg _) (t.nonneg _)).mp h
  refine mem_iUnion.mpr ⟨Fin.last k,?_⟩
  change Finsupp.mapDomain (Fin.predAbove (Fin.last k)) t.weights (Fin.last k) = 0
  rw [Finsupp.mapDomain,Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.single_apply]
  split_ifs with hj
  · have : j = (Fin.last k).castSucc ∨ j = Fin.last (k+1) := by
      rcases eq_or_ne j (Fin.last (k+1)) with hj' | hj'
      · exact Or.inr hj'
      · left
        obtain ⟨l,rfl⟩ := Fin.exists_castSucc_eq.mpr hj'
        rw [Fin.predAbove_last_castSucc] at hj
        rw [hj]
    rcases this with rfl | rfl
    · exact h1
    · exact h2
  · rfl

theorem continuousOn_collapseMap (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ)) :
    ContinuousOn (collapseMap e) (interior (collapseDomain e)) := by
  intro z₀ hz₀
  have hA : z₀ ∈ collapseDomain e := interior_subset hz₀
  refine ContinuousAt.continuousWithinAt (continuous_fst.continuousAt.prodMk ?_)
  have hc : Continuous fun w : (SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) × I =>
      ((w.2,collapseProjection k w.1.1),w.1.2) :=
    (continuous_snd.prodMk ((collapseProjection k).continuous.comp
      (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)
  have hat (s : I) : ContinuousAt (fun w : (SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) × I =>
      (e.coordinates ((w.2,collapseProjection k w.1.1),w.1.2)).2) (z₀,s) :=
    continuous_snd.continuousAt.comp ((e.coordinates.continuousAt (hA s).1).comp
      (f := fun w : (SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) × I =>
        ((w.2,collapseProjection k w.1.1),w.1.2)) (x := (z₀,s)) hc.continuousAt)
  by_cases h : z₀.1.weights (Fin.last k).castSucc + z₀.1.weights (Fin.last (k+1)) = 0
  · have hb := collapseProjection_mem_boundary h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hv (s : I) : (e.coordinates ((s,collapseProjection k z₀.1),z₀.2)).2 =
        (collapseMap e z₀).2 :=
      ((hA s).2 hb).trans ((hA (collapseTime z₀.1)).2 hb).symm
    have hu := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := z₀)
      (P := fun z s => dist (e.coordinates ((s,collapseProjection k z.1),z.2)).2
        (collapseMap e z₀).2 < ε)
      (fun s _ => by
        have h1 := Metric.tendsto_nhds.mp (hat s) ε hε
        beta_reduce at h1
        rw [hv s] at h1
        exact h1)
    filter_upwards [hu] with z hz
    exact hz (collapseTime z.1) (mem_univ _)
  · have ht : ContinuousAt (fun t : SimplexWeight ⦋k+1⦌ => collapseTime t) z₀.1 := by
      refine IsInducing.subtypeVal.continuousAt_iff.mpr ?_
      exact (continuous_simplexWeight (k+1) _).continuousAt.div
        ((continuous_simplexWeight (k+1) _).add (continuous_simplexWeight (k+1) _)).continuousAt h
    have hg : ContinuousAt (fun z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ) =>
        ((collapseTime z.1,collapseProjection k z.1),z.2)) z₀ :=
      ((ht.comp continuous_fst.continuousAt).prodMk
        ((collapseProjection k).continuous.comp continuous_fst).continuousAt).prodMk
        continuous_snd.continuousAt
    exact continuous_snd.continuousAt.comp
      ((e.coordinates.continuousAt (hA (collapseTime z₀.1)).1).comp
        (f := fun z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ) =>
          ((collapseTime z.1,collapseProjection k z.1),z.2)) (x := z₀) hg)

theorem collapseMap_collapseMap (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    {z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)} (hz : z ∈ collapseDomain e) :
    collapseMap e⁻¹ (collapseMap e z) = z := by
  have hs := (hz (collapseTime z.1)).1
  refine Prod.ext rfl ?_
  change (e.coordinates.symm ((collapseTime z.1,collapseProjection k z.1),
    (e.coordinates ((collapseTime z.1,collapseProjection k z.1),z.2)).2)).2 = z.2
  have h : e.coordinates ((collapseTime z.1,collapseProjection k z.1),z.2) =
      ((collapseTime z.1,collapseProjection k z.1),
        (e.coordinates ((collapseTime z.1,collapseProjection k z.1),z.2)).2) :=
    Prod.ext (e.projection_eq _ hs) rfl
  rw [←h,e.coordinates.left_inv hs]

theorem collapseMap_zero (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    (t : SimplexWeight ⦋k+1⦌) : collapseMap e (t,0) = (t,0) :=
  Prod.ext rfl (by
    change (e.coordinates ((collapseTime t,collapseProjection k t),0)).2 = 0
    rw [e.zero_apply])

theorem isConstantOnFaces_inv {g : FiberGerm (I × SimplexWeight ⦋k⦌) (Fin d → ℝ)}
    (h : IsConstantOnFaces g) : IsConstantOnFaces g⁻¹ := fun i => by
  rw [map_inv,map_inv,h i]

def collapseRepresentative (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    (he : IsConstantOnFaces (FiberGerm.mk e)) :
    FiberGermRepresentative (SimplexWeight ⦋k+1⦌) (Fin d → ℝ) := by
  have he' : IsConstantOnFaces (FiberGerm.mk e⁻¹) := isConstantOnFaces_inv he
  have hinv : (e⁻¹)⁻¹.coordinates = e.coordinates := e.coordinates.symm_symm
  have h₂ (z) (hz : z ∈ collapseDomain e⁻¹) : collapseMap e (collapseMap e⁻¹ z) = z := by
    have h := collapseMap_collapseMap e⁻¹ hz
    unfold collapseMap at h ⊢
    rwa [hinv] at h
  have hmem (e : FiberGermRepresentative (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
      (he : IsConstantOnFaces (FiberGerm.mk e)) (t : SimplexWeight ⦋k+1⦌) :
      (t,(0 : Fin d → ℝ)) ∈ interior (collapseDomain e) :=
    mem_interior_iff_mem_nhds.mpr (eventually_collapseDomain e he t)
  refine
    { coordinates :=
        { toFun := collapseMap e
          invFun := collapseMap e⁻¹
          source := interior (collapseDomain e) ∩ collapseMap e ⁻¹' interior (collapseDomain e⁻¹)
          target := interior (collapseDomain e⁻¹) ∩ collapseMap e⁻¹ ⁻¹' interior (collapseDomain e)
          map_source' := fun (z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) (hz : z ∈ interior (collapseDomain e) ∩
              collapseMap e ⁻¹' interior (collapseDomain e⁻¹)) => ⟨hz.2,by
            change collapseMap e⁻¹ (collapseMap e z) ∈ interior (collapseDomain e)
            rw [collapseMap_collapseMap e (interior_subset hz.1)]
            exact hz.1⟩
          map_target' := fun (z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) (hz : z ∈ interior (collapseDomain e⁻¹) ∩
              collapseMap e⁻¹ ⁻¹' interior (collapseDomain e)) => ⟨hz.2,by
            change collapseMap e (collapseMap e⁻¹ z) ∈ interior (collapseDomain e⁻¹)
            rw [h₂ z (interior_subset hz.1)]
            exact hz.1⟩
          left_inv' := fun (z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) (hz : z ∈ interior (collapseDomain e) ∩
            collapseMap e ⁻¹' interior (collapseDomain e⁻¹)) =>
              collapseMap_collapseMap e (interior_subset hz.1)
          right_inv' := fun (z : SimplexWeight ⦋k+1⦌ × (Fin d → ℝ)) (hz : z ∈ interior (collapseDomain e⁻¹) ∩
            collapseMap e⁻¹ ⁻¹' interior (collapseDomain e)) => h₂ z (interior_subset hz.1)
          open_source := (continuousOn_collapseMap e).isOpen_inter_preimage isOpen_interior
            isOpen_interior
          open_target := (continuousOn_collapseMap e⁻¹).isOpen_inter_preimage isOpen_interior
            isOpen_interior
          continuousOn_toFun := (continuousOn_collapseMap e).mono inter_subset_left
          continuousOn_invFun := (continuousOn_collapseMap e⁻¹).mono inter_subset_left }
      zero_mem := fun t => ⟨hmem e he t,by
        change collapseMap e (t,0) ∈ interior (collapseDomain e⁻¹)
        rw [collapseMap_zero]
        exact hmem e⁻¹ he' t⟩
      zero_apply := collapseMap_zero e
      projection_eq := fun _ _ => rfl }

theorem topModOHomotopic_of_constant (x y : TopModOSphere d k)
    (H : FiberGerm (I × SimplexWeight ⦋k⦌) (Fin d → ℝ)) (hH : IsConstantOnFaces H)
    (a b : FiberGerm (SimplexWeight ⦋k⦌) (Fin d → ℝ)) (ha : a ∈ orthGerms _ d)
    (hb : b ∈ orthGerms _ d)
    (h0 : FiberGerm.changeBase (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌)) H = x.val * a)
    (h1 : FiberGerm.changeBase (⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌)) H = y.val * b) :
    TopModOHomotopic x y := by
  induction H using Quotient.inductionOn with | _ e =>
  change IsConstantOnFaces (FiberGerm.mk e) at hH
  change FiberGerm.changeBase _ (FiberGerm.mk e) = _ at h0
  change FiberGerm.changeBase _ (FiberGerm.mk e) = _ at h1
  let w := FiberGerm.mk (collapseRepresentative e hH)
  have hdom (f : C(SimplexWeight ⦋k⦌,SimplexWeight ⦋k+1⦌)) :
      ∀ᶠ z in zeroSectionNeighborhoods (SimplexWeight ⦋k⦌) (Fin d → ℝ),
        (f z.1,z.2) ∈ collapseDomain e :=
    eventually_slice f (eventually_nhdsSet_iff_forall.mpr fun z hz => by
      obtain ⟨t,v⟩ := z
      obtain rfl : v = 0 := hz.2
      exact eventually_collapseDomain e hH t)
  have hproj (i : Fin (k+2)) (hi : i = (Fin.last k).castSucc ∨ i = Fin.last (k+1))
      (t : SimplexWeight ⦋k⦌) :
      collapseProjection k (simplexWeightsMap (SimplexCategory.δ i) t) = t := by
    have h : SimplexCategory.δ i ≫ SimplexCategory.σ (Fin.last k) = 𝟙 _ := by
      rcases hi with rfl | rfl
      · exact SimplexCategory.δ_comp_σ_self
      · rw [←Fin.succ_last]
        exact SimplexCategory.δ_comp_σ_succ
    have h' := DFunLike.congr_fun (simplexWeightsMap_comp (SimplexCategory.δ i)
      (SimplexCategory.σ (Fin.last k))) t
    rw [h,simplexWeightsMap_id] at h'
    exact h'.symm
  have hδ (i : Fin (k+2)) (t : SimplexWeight ⦋k⦌) (j : Fin (k+1)) :
      (simplexWeightsMap (SimplexCategory.δ i) t).weights (i.succAbove j) = t.weights j := by
    change Finsupp.mapDomain i.succAbove t.weights (i.succAbove j) = t.weights j
    exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _
  have hδ0 (i : Fin (k+2)) (t : SimplexWeight ⦋k⦌) :
      (simplexWeightsMap (SimplexCategory.δ i) t).weights i = 0 := by
    change Finsupp.mapDomain i.succAbove t.weights i = 0
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j,hj⟩ => Fin.succAbove_ne i j hj
  have face_k : germRestrict (SimplexCategory.δ (Fin.last k).castSucc) w =
      x.val * a := by
    rw [←h0]
    refine (FiberGerm.mk_eq_iff _ _).mpr (Eventually.of_forall fun z => ?_)
    have h₁ := hproj (Fin.last k).castSucc (Or.inl rfl) z.1
    have h₂ : collapseTime (simplexWeightsMap (SimplexCategory.δ (Fin.last k).castSucc) z.1) =
        0 := by
      apply Subtype.ext
      change (simplexWeightsMap (SimplexCategory.δ (Fin.last k).castSucc) z.1).weights
        (Fin.last k).castSucc / _ = 0
      rw [hδ0,zero_div]
    change (z.1,(e.coordinates ((collapseTime
        (simplexWeightsMap (SimplexCategory.δ (Fin.last k).castSucc) z.1),collapseProjection k
        (simplexWeightsMap (SimplexCategory.δ (Fin.last k).castSucc) z.1)),z.2)).2) =
      (z.1,(e.coordinates ((0,z.1),z.2)).2)
    change collapseProjection k
      (simplexWeightsMap (SimplexCategory.δ (Fin.last k).castSucc) z.1) = z.1 at h₁
    rw [h₂]
    exact congrArg (fun p => (z.1,(e.coordinates ((0,p),z.2)).2)) h₁
  have face_succ : germRestrict (SimplexCategory.δ (Fin.last (k+1))) w = y.val * b := by
    rw [←h1]
    refine (FiberGerm.mk_eq_iff _ _).mpr ?_
    filter_upwards [hdom (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))))] with z hz
    have h₁ := hproj (Fin.last (k+1)) (Or.inr rfl) z.1
    change (z.1,(e.coordinates ((collapseTime
        (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1),collapseProjection k
        (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1)),z.2)).2) =
      (z.1,(e.coordinates ((1,z.1),z.2)).2)
    refine Prod.ext rfl ?_
    have hA := hz 1
    change collapseProjection k
      (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1) = z.1 at h₁
    change (((1 : I),collapseProjection k
        (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1)),z.2) ∈
        e.coordinates.source ∧ (collapseProjection k
          (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1) ∈ prismBoundary k →
        (e.coordinates ((1,collapseProjection k
          (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1)),z.2)).2 =
        (e.coordinates ((0,collapseProjection k
          (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1)),z.2)).2) at hA
    rw [h₁] at hA ⊢
    have h₀ : (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1).weights
        (Fin.last (k+1)) = 0 := hδ0 _ _
    have h₃ : (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1).weights
        (Fin.last k).castSucc = z.1.weights (Fin.last k) := by
      have h := hδ (Fin.last (k+1)) z.1 (Fin.last k)
      rwa [Fin.succAbove_last] at h
    by_cases hq : z.1.weights (Fin.last k) = 0
    · have h₂ : collapseTime (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1) =
          0 := by
        apply Subtype.ext
        change _ / _ = (0 : ℝ)
        rw [h₃,hq,zero_div]
      rw [h₂]
      exact (hA.2 (mem_iUnion.mpr ⟨Fin.last k,hq⟩)).symm
    · have h₂ : collapseTime (simplexWeightsMap (SimplexCategory.δ (Fin.last (k+1))) z.1) =
          1 := by
        apply Subtype.ext
        change _ / _ = (1 : ℝ)
        rw [h₃,h₀,add_zero,div_self hq]
      rw [h₂]
  refine ⟨w,fun i hi => ?_,?_,?_⟩
  · let f := simplexWeightsMap (SimplexCategory.δ i)
    let g : C(SimplexWeight ⦋k⦌,SimplexWeight ⦋k⦌) := (collapseProjection k).comp f
    let j : Fin (k+1) := ⟨i.val,by omega⟩
    have hgf (t : SimplexWeight ⦋k⦌) : g t ∈ faceSet k j := by
      change Finsupp.mapDomain (Fin.predAbove (Fin.last k))
        (Finsupp.mapDomain i.succAbove t.weights) j = 0
      rw [←Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨l,hl⟩ => ?_
      have h1 : i.succAbove l ≠ i := Fin.succAbove_ne i l
      apply h1
      apply Fin.ext
      have h2 := congrArg Fin.val hl
      simp only [Function.comp_apply,j] at h2
      rcases le_or_gt (i.succAbove l) (Fin.last k).castSucc with h3 | h3
      · rw [Fin.predAbove_of_le_castSucc _ _ h3] at h2
        simpa using h2
      · rw [Fin.predAbove_of_castSucc_lt _ _ h3] at h2
        have h4 : k < (i.succAbove l).val := h3
        simp only [Fin.val_pred] at h2
        omega
    have hw : germRestrict (SimplexCategory.δ i) w =
        FiberGerm.changeBase g (FiberGerm.changeBase
          (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
            C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌)) (FiberGerm.mk e)) := by
      refine (FiberGerm.mk_eq_iff _ _).mpr ?_
      filter_upwards [hdom f] with z hz
      change (z.1,(e.coordinates ((collapseTime (f z.1),g z.1),z.2)).2) =
        (z.1,(e.coordinates ((0,g z.1),z.2)).2)
      exact Prod.ext rfl ((hz (collapseTime (f z.1))).2 (mem_iUnion.mpr ⟨j,hgf z.1⟩))
    change germRestrict (SimplexCategory.δ i) w ∈ orthGerms (SimplexWeight ⦋k⦌) d
    rw [hw,h0]
    let g' : C(SimplexWeight ⦋k⦌,faceSet k j) := ⟨fun t => ⟨g t,hgf t⟩,
      g.continuous.subtype_mk _⟩
    have hg : g = (⟨Subtype.val,continuous_subtype_val⟩ :
        C(faceSet k j,SimplexWeight ⦋k⦌)).comp g' := rfl
    rw [map_mul]
    refine mul_mem ?_ (changeBase_mem_orthGerms g ha)
    rw [hg,←changeBase_changeBase]
    exact changeBase_mem_orthGerms g' (sphere_face_mem_orthGerms x j)
  · change x.val⁻¹ * germRestrict (SimplexCategory.δ (Fin.last k).castSucc) w ∈
      orthGerms (SimplexWeight ⦋k⦌) d
    rw [face_k,inv_mul_cancel_left]
    exact ha
  · change y.val⁻¹ * germRestrict (SimplexCategory.δ (Fin.last (k+1))) w ∈
      orthGerms (SimplexWeight ⦋k⦌) d
    rw [face_succ,inv_mul_cancel_left]
    exact hb

end Collapse

theorem topModOHomotopic_of_family {k : ℕ} (x y : TopModOSphere d k)
    (H : FiberGerm (I × SimplexWeight ⦋k⦌) (Fin d → ℝ))
    (a b : FiberGerm (SimplexWeight ⦋k⦌) (Fin d → ℝ)) (ha : a ∈ orthGerms _ d)
    (hb : b ∈ orthGerms _ d)
    (h0 : FiberGerm.changeBase (⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌)) H = x.val * a)
    (h1 : FiberGerm.changeBase (⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩ :
      C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌)) H = y.val * b)
    (hrel : ∀ i : Fin (k+1), FiberGerm.changeBase (⟨fun z => (z.1,z.2.1),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
      C(I × faceSet k i,I × SimplexWeight ⦋k⦌)) H ∈ orthGerms (I × faceSet k i) d) :
    TopModOHomotopic x y := by
  let zp : C(I × SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌) :=
    ⟨fun z => (0,z.2),continuous_const.prodMk continuous_snd⟩
  let ι : C(prismBase k,I × SimplexWeight ⦋k⦌) := ⟨Subtype.val,continuous_subtype_val⟩
  let at0 : C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌) :=
    ⟨fun p => (0,p),continuous_const.prodMk continuous_id⟩
  let pr : C(I × SimplexWeight ⦋k⦌,SimplexWeight ⦋k⦌) := ContinuousMap.snd
  have hzp : zp = at0.comp pr := rfl
  let D : FiberGerm (prismBase k) (Fin d → ℝ) :=
    FiberGerm.changeBase ι ((FiberGerm.changeBase zp H)⁻¹ * H)
  have hD1 {S : Type} [TopologicalSpace S] (f : C(S,prismBase k)) :
      FiberGerm.changeBase f D =
        (FiberGerm.changeBase (zp.comp (ι.comp f)) H)⁻¹ * FiberGerm.changeBase (ι.comp f) H := by
    rw [changeBase_changeBase,map_mul,map_inv,changeBase_changeBase]
  have hD : D ∈ orthGerms (prismBase k) d := by
    let T : Option (Fin (k+1)) → Set (prismBase k) := fun o =>
      o.elim {z | z.1.1 = 0} fun i => {z | z.1.2 ∈ faceSet k i}
    refine germ_injective_of_points T (fun o => ?_) (fun z => ?_) fun o => ?_
    · cases o with
      | none => exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
      | some i =>
        exact (isClosed_faceSet k i).preimage (continuous_snd.comp continuous_subtype_val)
    · rcases z.2 with h | ⟨i,hi⟩
      · exact ⟨none,h⟩
      · exact ⟨some i,hi⟩
    · rw [hD1]
      cases o with
      | none =>
        have h : zp.comp (ι.comp ⟨Subtype.val,continuous_subtype_val⟩) =
            ι.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(T none,prismBase k)) :=
          ContinuousMap.ext fun z => Prod.ext z.2.symm rfl
        rw [h,inv_mul_cancel]
        exact one_mem _
      | some i =>
        let f : C(T (some i),I × faceSet k i) :=
          ⟨fun z => (z.1.1.1,⟨z.1.1.2,z.2⟩),
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
              ((continuous_snd.comp
                (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)⟩
        let v : C(faceSet k i,SimplexWeight ⦋k⦌) := ⟨Subtype.val,continuous_subtype_val⟩
        have h₁ : zp.comp (ι.comp ⟨Subtype.val,continuous_subtype_val⟩) =
            at0.comp (v.comp (ContinuousMap.snd.comp f)) := rfl
        have h₂ : ι.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(T (some i),prismBase k)) =
            (⟨fun z => (z.1,z.2.1),
              continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩ :
              C(I × faceSet k i,I × SimplexWeight ⦋k⦌)).comp f := rfl
        rw [h₁,h₂,←changeBase_changeBase at0 (v.comp (ContinuousMap.snd.comp f)),h0,
          ←changeBase_changeBase v (ContinuousMap.snd.comp f),
          ←changeBase_changeBase ContinuousMap.snd f,←changeBase_changeBase _ f H]
        refine mul_mem (inv_mem (changeBase_mem_orthGerms f (changeBase_mem_orthGerms _ ?_)))
          (changeBase_mem_orthGerms f (hrel i))
        rw [map_mul]
        exact mul_mem (sphere_face_mem_orthGerms x i) (changeBase_mem_orthGerms v ha)
  obtain ⟨r,hr⟩ := exists_prismRetraction k
  let E := FiberGerm.changeBase r D
  have hE : E ∈ orthGerms (I × SimplexWeight ⦋k⦌) d := changeBase_mem_orthGerms r hD
  have hEr {S : Type} [TopologicalSpace S] (f : C(S,I × SimplexWeight ⦋k⦌))
      (hf : ∀ s, f s ∈ prismBase k) :
      FiberGerm.changeBase f E =
        (FiberGerm.changeBase (zp.comp f) H)⁻¹ * FiberGerm.changeBase f H := by
    let f' : C(S,prismBase k) := ⟨fun s => ⟨f s,hf s⟩,f.continuous.subtype_mk _⟩
    have h : r.comp f = f' := ContinuousMap.ext fun s => hr (f' s)
    change FiberGerm.changeBase f (FiberGerm.changeBase r D) = _
    rw [changeBase_changeBase,h,hD1]
    rfl
  have hE0 : FiberGerm.changeBase at0 E = 1 := by
    rw [hEr at0 fun _ => Or.inl rfl,show zp.comp at0 = at0 from rfl,inv_mul_cancel]
  have hEz : FiberGerm.changeBase zp E = 1 := by
    rw [hzp,←changeBase_changeBase,hE0,map_one]
  let H' := H * E⁻¹
  have hH' : IsConstantOnFaces H' := by
    intro i
    let f : C(I × faceSet k i,I × SimplexWeight ⦋k⦌) :=
      ⟨fun z => (z.1,z.2.1),
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
    change FiberGerm.changeBase f H' = FiberGerm.changeBase (zp.comp f) H'
    have h₁ : FiberGerm.changeBase f H' = FiberGerm.changeBase (zp.comp f) H := by
      change FiberGerm.changeBase f (H * E⁻¹) = _
      rw [map_mul,map_inv,hEr f fun z => Or.inr ⟨i,z.2.2⟩,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]
    have h₂ : FiberGerm.changeBase (zp.comp f) H' = FiberGerm.changeBase (zp.comp f) H := by
      change FiberGerm.changeBase (zp.comp f) (H * E⁻¹) = _
      rw [map_mul,map_inv,←changeBase_changeBase zp f E,hEz,map_one,inv_one,mul_one]
    rw [h₁,h₂]
  let at1 : C(SimplexWeight ⦋k⦌,I × SimplexWeight ⦋k⦌) :=
    ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩
  have hE1 : FiberGerm.changeBase at1 E ∈ orthGerms (SimplexWeight ⦋k⦌) d :=
    changeBase_mem_orthGerms at1 hE
  refine topModOHomotopic_of_constant x y H' hH' a (b * (FiberGerm.changeBase at1 E)⁻¹) ha
    (mul_mem hb (inv_mem hE1)) ?_ ?_
  · change FiberGerm.changeBase at0 (H * E⁻¹) = _
    rw [map_mul,map_inv,hE0,inv_one,mul_one]
    exact h0
  · change FiberGerm.changeBase at1 (H * E⁻¹) = _
    rw [map_mul,map_inv,h1,mul_assoc]

end Novikov.StableSmoothing
