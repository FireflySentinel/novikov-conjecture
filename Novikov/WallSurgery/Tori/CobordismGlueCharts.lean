module

public import Novikov.WallSurgery.Tori.CobordismGlueTop

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)

variable {k n : ℕ}

theorem isOpen_image_of_isLocalDiffeomorphAt {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (h : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, he⟩ := Novikov.WallSurgery.Normal.exists_partialDiffeomorph (h x hx)
  have hfx : f x = Φ.toOpenPartialHomeomorph x := he hxΦ
  have hopen : IsOpen (Φ.toOpenPartialHomeomorph '' (Φ.source ∩ U)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
      inter_subset_left
  refine mem_of_superset (hopen.mem_nhds (hfx ▸ mem_image_of_mem _ ⟨hxΦ, hx⟩)) ?_
  rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
  exact ⟨z, hzU, he hz⟩

def faceColl (v : HandleSphere k) (t : Fin n → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hσ1 : σ < 1) :
    collarDomain k n ⊤ :=
  ⟨(v, t, ⟨σ, hσ, hσ1.le⟩), trivial, hσ1⟩

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

def C (_ : GlueData c c') : BandDomain k n → c.data.2.manifold := c.data.2.collar.toFun

def C' (_ : GlueData c c') : BandDomain k n → c'.data.2.manifold :=
  c'.reverse.data.2.collar.toFun

theorem map_C (a : BandDomain k n) : c.data.2.map (D.C a) = collarPoint a.1 :=
  c.data.2.collar.map_toFun a

theorem map_C' (a : BandDomain k n) :
    c'.reverse.data.2.map (D.C' a) = collarPoint a.1 :=
  c'.reverse.data.2.collar.map_toFun a

theorem isLocalDiffeomorph_C : IsLocalDiffeomorph (collarModel (k + 1) n)
    (manifoldModel (k + 1 + n)) ∞ D.C := c.data.2.collar.isLocalDiffeomorph

theorem isLocalDiffeomorph_C' : IsLocalDiffeomorph (collarModel (k + 1) n)
    (manifoldModel (k + 1 + n)) ∞ D.C' := c'.reverse.data.2.collar.isLocalDiffeomorph

theorem continuous_C : Continuous D.C := D.isLocalDiffeomorph_C.contMDiff.continuous

theorem continuous_C' : Continuous D.C' := D.isLocalDiffeomorph_C'.contMDiff.continuous

theorem isOpenMap_C : IsOpenMap D.C := D.isLocalDiffeomorph_C.isLocalHomeomorph.isOpenMap

theorem isOpenMap_C' : IsOpenMap D.C' := D.isLocalDiffeomorph_C'.isLocalHomeomorph.isOpenMap

theorem C_face (v : HandleSphere k) (t : Fin n → ℝ) {σ τ : ℝ} (hσ : 0 ≤ σ) (hσ4 : σ ≤ 1 / 4)
    (hτ : 0 ≤ τ) (hτ2 : τ ≤ 1 / 2) (h₁ : |σ| < 1 / 2) (h₂ : τ < 1) :
    D.C (bandPoint v t σ τ h₁ hτ h₂) =
      D.κ (y'.collar.toFun (faceColl v t σ hσ (by linarith)),
        ⟨τ, hτ, h₂.le⟩) :=
  (D.hκ.collar _ _ _ hσ4 hτ2 rfl).symm

theorem C'_face (v : HandleSphere k) (t : Fin n → ℝ) {σ τ : ℝ} (hσ : 0 ≤ σ) (hσ4 : σ ≤ 1 / 4)
    (hτ : 0 ≤ τ) (hτ2 : τ ≤ 1 / 2) (h₁ : |σ| < 1 / 2) (h₂ : τ < 1) :
    D.C' (bandPoint v t σ τ h₁ hτ h₂) =
      D.κ' (y'.collar.toFun (faceColl v t σ hσ (by linarith)),
        ⟨τ, hτ, h₂.le⟩) :=
  (D.hκ'.collar _ _ _ hσ4 hτ2 rfl).symm

theorem continuous_sig : Continuous (sig (k := k) (n := n)) := by
  have h : Continuous fun a : BandDomain k n => (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact continuousOn_merSig.comp_continuous h fun a => norm_discX_band a.2.1

theorem continuous_dep : Continuous (dep (k := k) (n := n)) :=
  continuous_subtype_val.comp
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

theorem continuous_dirn : Continuous (dirn (k := k) (n := n)) := by
  have h : Continuous fun a : BandDomain k n => (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact (continuousOn_merDir.comp_continuous h fun a => norm_discX_band a.2.1).subtype_mk _

theorem continuous_bandPoint {Y : Type*} [TopologicalSpace Y] {v : Y → HandleSphere k}
    {t : Y → Fin n → ℝ} {σ s : Y → ℝ} {hσ : ∀ y, |σ y| < 1 / 2} {hs : ∀ y, 0 ≤ s y}
    {hs1 : ∀ y, s y < 1} (cv : Continuous v) (ct : Continuous t) (cσ : Continuous σ)
    (cs : Continuous s) :
    Continuous fun y => bandPoint (v y) (t y) (σ y) (s y) (hσ y) (hs y) (hs1 y) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (ct.prodMk (cs.subtype_mk _))) _
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun y => merPt (v y : EuclideanSpace ℝ (Fin k)) (σ y) 0 :=
    continuousOn_univ.1 (continuous_merPt
      (continuous_subtype_val.comp cv).continuousOn cσ.continuousOn continuousOn_const)
  exact h.congr fun y => (coe_faceSphere _ _).symm

theorem continuous_phiBand : Continuous (phiBand (k := k) (n := n)) := by
  have hβ : Continuous fun a : BandDomain k n => (sig a, dep a / 4) :=
    continuous_sig.prodMk (continuous_dep.div_const 4)
  exact continuous_bandPoint continuous_dirn
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_foldSig.comp hβ) (continuous_foldDep.comp hβ)

theorem continuous_rootPt : Continuous (rootPt (k := k) (n := n)) :=
  continuousOn_halfRoot.comp_continuous (continuous_sig.prodMk continuous_dep)
    fun a => dep_nonneg a

theorem isOpen_nearRoot : IsOpen {a : BandDomain k n | NearRoot a} :=
  (isOpen_lt (Complex.continuous_re.comp continuous_rootPt) continuous_const).inter
    (isOpen_lt (Complex.continuous_im.comp continuous_rootPt).abs continuous_const)

theorem isOpen_unphi (ε : ℝ) (hε : |ε| = 1) {A : Set (BandDomain k n)} (hA : IsOpen A) :
    IsOpen {b : BandDomain k n | ∃ h : NearRoot b, unphiBand ε hε b h ∈ A} := by
  have hc : Continuous fun x : {b : BandDomain k n | NearRoot b} => unphiBand ε hε x.1 x.2 := by
    have h := continuous_rootPt.comp (continuous_subtype_val
      (p := fun b : BandDomain k n => NearRoot b))
    exact continuous_bandPoint (continuous_dirn.comp continuous_subtype_val)
      (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
      (continuous_const.mul (Complex.continuous_im.comp h))
      (continuous_const.mul (Complex.continuous_re.comp h))
  have e : {b : BandDomain k n | ∃ h : NearRoot b, unphiBand ε hε b h ∈ A} =
      Subtype.val '' ((fun x : {b : BandDomain k n | NearRoot b} =>
        unphiBand ε hε x.1 x.2) ⁻¹' A) := by
    ext b
    exact ⟨fun ⟨h, hm⟩ => ⟨⟨b, h⟩, hm, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩⟩
  rw [e]
  exact isOpen_nearRoot.isOpenMap_subtype_val _ (hA.preimage hc)

def γ (a : BandDomain k n) : D.Space :=
  if sig a ≤ 0 then D.inl (D.C (phiBand a)) else D.inr (D.C' (phiBand a))

theorem phiBand_of_sig_eq_zero {a : BandDomain k n} (h : sig a = 0) :
    phiBand a = bandPoint (dirn a) a.1.2.1 (dep a / 4) 0
      (by rw [abs_of_nonneg (div_nonneg (dep_nonneg a) zero_le_four)]; linarith [dep_lt a])
      le_rfl one_pos := by
  have hβ : 0 ≤ dep a / 4 := div_nonneg (dep_nonneg a) zero_le_four
  have e₁ : foldSig (sig a) (dep a / 4) = dep a / 4 := by
    rw [h, foldSig, zero_pow two_ne_zero, sub_zero, zero_add, Real.sqrt_sq hβ, sq,
      mul_self_div_self]
  have e₂ : foldDep (sig a) (dep a / 4) = 0 := by
    rw [h, foldDep, abs_zero, mul_zero, zero_mul, zero_div]
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl (Subtype.ext e₂)))
  change faceSphere _ (foldSig (sig a) (dep a / 4)) = faceSphere _ (dep a / 4)
  rw [e₁]

theorem C_phiBand_of_sig_eq_zero {a : BandDomain k n} (h : sig a = 0) :
    D.C (phiBand a) = D.u (y'.collar.toFun (faceColl (dirn a) a.1.2.1 (dep a / 4)
      (div_nonneg (dep_nonneg a) zero_le_four) (by linarith [dep_lt a]))) := by
  have h4 : dep a / 4 ≤ 1 / 4 := by linarith [dep_lt a]
  rw [phiBand_of_sig_eq_zero h, D.C_face _ _ (div_nonneg (dep_nonneg a) zero_le_four) h4 le_rfl
    (by norm_num)]
  exact D.hκ.zero _

theorem C'_phiBand_of_sig_eq_zero {a : BandDomain k n} (h : sig a = 0) :
    D.C' (phiBand a) = D.l (y'.collar.toFun (faceColl (dirn a) a.1.2.1 (dep a / 4)
      (div_nonneg (dep_nonneg a) zero_le_four) (by linarith [dep_lt a]))) := by
  have h4 : dep a / 4 ≤ 1 / 4 := by linarith [dep_lt a]
  rw [phiBand_of_sig_eq_zero h, D.C'_face _ _ (div_nonneg (dep_nonneg a) zero_le_four) h4 le_rfl
    (by norm_num)]
  exact D.hκ'.zero _

theorem inl_C_eq_inr_C' {a : BandDomain k n} (h : sig a = 0) :
    D.inl (D.C (phiBand a)) = D.inr (D.C' (phiBand a)) := by
  rw [D.C_phiBand_of_sig_eq_zero h, D.C'_phiBand_of_sig_eq_zero h]
  exact D.inl_u _

theorem γ_of_nonpos {a : BandDomain k n} (h : sig a ≤ 0) : D.γ a = D.inl (D.C (phiBand a)) :=
  ite_eq_left h

theorem γ_of_nonneg {a : BandDomain k n} (h : 0 ≤ sig a) :
    D.γ a = D.inr (D.C' (phiBand a)) := by
  rcases h.eq_or_lt with h | h
  · rw [D.γ_of_nonpos h.symm.le, D.inl_C_eq_inr_C' h.symm]
  · exact ite_eq_right h.not_ge

theorem continuous_γ : Continuous D.γ :=
  continuous_if_le continuous_sig continuous_const
    ((D.continuous_inl.comp (D.continuous_C.comp continuous_phiBand)).continuousOn)
    ((D.continuous_inr.comp (D.continuous_C'.comp continuous_phiBand)).continuousOn)
    fun _ h => D.inl_C_eq_inr_C' h

theorem norm_collarPoint_eq_one {a : BandDomain k n}
    (h : ‖((collarPoint a.1).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) : dep a = 0 := by
  rw [collarPoint_fst, norm_merPt (norm_dirn a) _ (by linarith [dep_lt a])] at h
  linarith

theorem γ_eq_inl {a : BandDomain k n} {w : c.data.2.manifold} :
    D.γ a = D.inl w ↔ sig a ≤ 0 ∧ w = D.C (phiBand a) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ D.γ_of_nonpos h⟩
  by_cases hs : sig a ≤ 0
  · rw [D.γ_of_nonpos hs] at h
    exact ⟨hs, (D.inl_injective h).symm⟩
  exfalso
  have hpos := not_le.1 hs
  rw [D.γ_of_nonneg hpos.le] at h
  obtain ⟨q, -, hq⟩ := D.inl_eq_inr.1 h.symm
  have hmem : D.C' (phiBand a) ∈ upperFace c'.reverse.data.2 := by
    have h1 : D.l q ∈ lowerFace c'.data.2 := D.m'.range_lower ▸ mem_range_self q
    rw [hq]
    exact c'.data.2.upperFace_reflect.symm ▸ h1
  have hup := hmem.2
  rw [D.map_C'] at hup
  obtain ⟨h1, h2⟩ := hup
  have hd : foldDep (sig a) (dep a / 4) = 0 := norm_collarPoint_eq_one h1
  have hr : 0 < Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hpos 2) (sq_nonneg _))
  have hβ : dep a / 4 = 0 := by
    rw [foldDep, div_eq_zero_iff] at hd
    rcases hd with hd | hd
    · rcases mul_eq_zero.1 hd with hd | hd
      · exact absurd hd (mul_ne_zero two_ne_zero (abs_ne_zero.2 hpos.ne'))
      · exact hd
    · exact absurd hd hr.ne'
  have hσ : foldSig (sig a) (dep a / 4) = -sig a := by
    rw [hβ, foldSig, zero_pow two_ne_zero, zero_sub, add_zero, Real.sqrt_sq hpos.le]
    field_simp
  change 0 ≤ ((collarPoint (phiBand a).1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) at h2
  rw [collarPoint_fst, merPt_last, sig_phiBand, dep_phiBand, hd, hσ, zero_div, sub_zero,
    one_mul] at h2
  have hp := Real.pi_pos
  have hlt := abs_sig a
  rw [abs_of_pos hpos] at hlt
  have : Real.sin (Real.pi * -sig a / 4) < 0 := by
    rw [show Real.pi * -sig a / 4 = -(Real.pi * sig a / 4) by ring, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hp hpos) four_pos) (by nlinarith)
  linarith

theorem γ_eq_inr {a : BandDomain k n} {w' : c'.data.2.manifold} :
    D.γ a = D.inr w' ↔ 0 ≤ sig a ∧ w' = D.C' (phiBand a) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ D.γ_of_nonneg h⟩
  by_cases hs : 0 ≤ sig a
  · rw [D.γ_of_nonneg hs] at h
    exact ⟨hs, (D.inr_injective h).symm⟩
  exfalso
  have hneg := not_le.1 hs
  rw [D.γ_of_nonpos hneg.le] at h
  obtain ⟨q, hq, -⟩ := D.inl_eq_inr.1 h
  have hmem : D.C (phiBand a) ∈ upperFace c.data.2 := by
    rw [hq]
    exact D.m.range_upper ▸ mem_range_self q
  have hup := hmem.2
  rw [D.map_C] at hup
  obtain ⟨h1, h2⟩ := hup
  have hd : foldDep (sig a) (dep a / 4) = 0 := norm_collarPoint_eq_one h1
  have hr : 0 < Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_neg hneg) (sq_nonneg _))
  have hβ : dep a / 4 = 0 := by
    rw [foldDep, div_eq_zero_iff] at hd
    rcases hd with hd | hd
    · rcases mul_eq_zero.1 hd with hd | hd
      · exact absurd hd (mul_ne_zero two_ne_zero (abs_ne_zero.2 hneg.ne))
      · exact hd
    · exact absurd hd hr.ne'
  have hσ : foldSig (sig a) (dep a / 4) = sig a := by
    have hnn : 0 ≤ -sig a := by linarith
    rw [hβ, foldSig, zero_pow two_ne_zero, zero_sub, add_zero, ← neg_sq (sig a),
      Real.sqrt_sq hnn, neg_sq]
    field_simp
  change 0 ≤ ((collarPoint (phiBand a).1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) at h2
  rw [collarPoint_fst, merPt_last, sig_phiBand, dep_phiBand, hd, hσ, zero_div, sub_zero,
    one_mul] at h2
  have hp := Real.pi_pos
  have hlt := abs_sig a
  rw [abs_of_neg hneg] at hlt
  have : Real.sin (Real.pi * sig a / 4) < 0 := by
    rw [show Real.pi * sig a / 4 = -(Real.pi * -sig a / 4) by ring, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hp (neg_pos.2 hneg)) four_pos)
      (by nlinarith)
  linarith

theorem preimage_inl_γ (A : Set (BandDomain k n)) :
    D.inl ⁻¹' (D.γ '' A) =
      D.C '' {b | ∃ h : NearRoot b, unphiBand (-1) (by norm_num) b h ∈ A} := by
  ext w
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨hs, rfl⟩ := D.γ_eq_inl.1 e
    refine ⟨phiBand a, ⟨nearRoot_phiBand a, ?_⟩, rfl⟩
    rwa [unphiBand_phiBand (-1) (by norm_num) a (by rw [abs_of_nonpos hs]; ring)]
  · rintro ⟨b, ⟨h, hb⟩, rfl⟩
    refine ⟨_, hb, D.γ_eq_inl.2 ⟨?_, ?_⟩⟩
    · rw [show sig (unphiBand (-1) (by norm_num) b h) = -1 * (rootPt b).im from sig_bandPoint ..]
      linarith [(rootPt_nonneg b).2]
    · rw [phiBand_unphiBand]

theorem preimage_inr_γ (A : Set (BandDomain k n)) :
    D.inr ⁻¹' (D.γ '' A) =
      D.C' '' {b | ∃ h : NearRoot b, unphiBand 1 (by norm_num) b h ∈ A} := by
  ext w
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨hs, rfl⟩ := D.γ_eq_inr.1 e
    refine ⟨phiBand a, ⟨nearRoot_phiBand a, ?_⟩, rfl⟩
    rwa [unphiBand_phiBand 1 (by norm_num) a (by rw [abs_of_nonneg hs]; ring)]
  · rintro ⟨b, ⟨h, hb⟩, rfl⟩
    refine ⟨_, hb, D.γ_eq_inr.2 ⟨?_, ?_⟩⟩
    · rw [show sig (unphiBand 1 (by norm_num) b h) = 1 * (rootPt b).im from sig_bandPoint ..]
      linarith [(rootPt_nonneg b).2]
    · rw [phiBand_unphiBand]

theorem isOpenMap_γ : IsOpenMap D.γ := fun A hA => by
  refine D.isOpen_iff.2 ⟨?_, ?_⟩
  · rw [D.preimage_inl_γ]
    exact D.isOpenMap_C _ (isOpen_unphi _ _ hA)
  · rw [D.preimage_inr_γ]
    exact D.isOpenMap_C' _ (isOpen_unphi _ _ hA)

theorem γ_eq_of_C_eq {a a' : BandDomain k n} (h : D.C a = D.C a') : D.γ a = D.γ a' := by
  obtain ⟨hu, ht, hs⟩ := (c.data.2.collar.eq_iff a a').1 h
  have e₁ : sig a = sig a' :=
    congrArg (fun u : HandleSphere (k + 1) => merSig (u : EuclideanSpace ℝ (Fin (k + 1)))) hu
  have e₂ : dirn a = dirn a' := Subtype.ext
    (congrArg (fun u : HandleSphere (k + 1) => merDir (u : EuclideanSpace ℝ (Fin (k + 1)))) hu)
  have e₃ : dep a = dep a' := congrArg Subtype.val hs
  have hu' : (phiBand a).1.1 = (phiBand a').1.1 := by
    change faceSphere (dirn a) (foldSig (sig a) (dep a / 4)) =
      faceSphere (dirn a') (foldSig (sig a') (dep a' / 4))
    rw [e₁, e₂, e₃]
  have hs' : (phiBand a).1.2.2 = (phiBand a').1.2.2 := by
    refine Subtype.ext ?_
    change foldDep (sig a) (dep a / 4) = foldDep (sig a') (dep a' / 4)
    rw [e₁, e₃]
  have h₁ : D.C (phiBand a) = D.C (phiBand a') :=
    (c.data.2.collar.eq_iff _ _).2 ⟨hu', ht, hs'⟩
  have h₂ : D.C' (phiBand a) = D.C' (phiBand a') :=
    (c'.reverse.data.2.collar.eq_iff _ _).2 ⟨hu', ht, hs'⟩
  rw [γ, γ, e₁, h₁, h₂]

def inner (_ : GlueData c c') : Set y'.manifold :=
  {q | ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ < 1}

theorem isOpen_inner : IsOpen D.inner :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
    (continuous_fst.comp y'.map.continuous))) continuous_const

theorem notMem_boundary_of_inner {q : y'.manifold} (hq : q ∈ D.inner) :
    q ∉ (manifoldModel (k + n)).boundary y'.manifold := fun h =>
  (ne_of_lt hq) (y'.norm_map q h)

theorem norm_map_collar (a : collarDomain k n ⊤) :
    ‖((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ = 1 - (a.1.2.2 : ℝ) / 2 := by
  rw [y'.collar.map_toFun]
  change ‖(1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
    Real.norm_of_nonneg (by linarith [a.1.2.2.2.2])]

theorem exists_of_notMem_inner {q : y'.manifold} (hq : q ∉ D.inner) :
    ∃ a : collarDomain k n ⊤, y'.collar.toFun a = q ∧ (a.1.2.2 : ℝ) = 0 := by
  have h1 : 1 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ := not_lt.1 hq
  obtain ⟨a, ha⟩ := exists_collar_eq y' (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) h1)
  refine ⟨a, ha, ?_⟩
  have h2 := norm_map_collar (y' := y') a
  rw [ha] at h2
  have h3 := a.1.2.2.2.1
  linarith

def seam (q : y'.manifold) (τ : ℝ) : D.Space :=
  if τ ≤ 0 then D.inl (D.κ (q, projIcc 0 1 zero_le_one (-τ)))
  else D.inr (D.κ' (q, projIcc 0 1 zero_le_one τ))

theorem κ_zero_eq (q : y'.manifold) :
    D.inl (D.κ (q, 0)) = D.inr (D.κ' (q, 0)) := by
  rw [D.hκ.zero, D.hκ'.zero]
  exact D.inl_u q

theorem seam_of_nonpos (q : y'.manifold) {τ : ℝ} (h : τ ≤ 0) :
    D.seam q τ = D.inl (D.κ (q, projIcc 0 1 zero_le_one (-τ))) := ite_eq_left h

theorem seam_of_nonneg (q : y'.manifold) {τ : ℝ} (h : 0 ≤ τ) :
    D.seam q τ = D.inr (D.κ' (q, projIcc 0 1 zero_le_one τ)) := by
  rcases h.eq_or_lt with h | h
  · subst h
    rw [D.seam_of_nonpos q le_rfl, neg_zero, projIcc_left]
    exact D.κ_zero_eq q
  · exact ite_eq_right h.not_ge

theorem continuous_seam : Continuous fun p : y'.manifold × ℝ => D.seam p.1 p.2 := by
  refine continuous_if_le continuous_snd continuous_const
    (D.continuous_inl.comp (D.hκ.continuous.comp (continuous_fst.prodMk
      (continuous_projIcc.comp continuous_snd.neg)))).continuousOn
    (D.continuous_inr.comp (D.hκ'.continuous.comp (continuous_fst.prodMk
      (continuous_projIcc.comp continuous_snd)))).continuousOn
    fun p h => ?_
  change p.2 = 0 at h
  rw [h, neg_zero, projIcc_left]
  exact D.κ_zero_eq p.1

theorem seam_eq_inl {q : y'.manifold} {τ : ℝ} (h1 : |τ| < 1) {w : c.data.2.manifold} :
    D.seam q τ = D.inl w ↔ τ ≤ 0 ∧ w = D.κ (q, projIcc 0 1 zero_le_one (-τ)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ D.seam_of_nonpos q h⟩
  by_cases hs : τ ≤ 0
  · rw [D.seam_of_nonpos q hs] at h
    exact ⟨hs, (D.inl_injective h).symm⟩
  exfalso
  have hpos := not_le.1 hs
  rw [D.seam_of_nonneg q hpos.le] at h
  obtain ⟨q0, -, hq⟩ := D.inl_eq_inr.1 h.symm
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, (le_abs_self _).trans h1.le⟩
  have h2 : ((q, projIcc 0 1 zero_le_one τ) : y'.manifold × unitInterval) = (q0, 0) := by
    refine D.hκ'.injOn ?_ ?_ (hq.trans (D.hκ'.zero q0).symm)
    · change ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem _ hτ]
      exact lt_of_le_of_lt (le_abs_self _) h1
    · exact zero_lt_one' ℝ
  have h3 := congrArg (fun p : y'.manifold × unitInterval => (p.2 : ℝ)) h2
  change ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ) = 0 at h3
  rw [projIcc_of_mem _ hτ] at h3
  exact hpos.ne' h3

theorem seam_eq_inr {q : y'.manifold} {τ : ℝ} (h1 : |τ| < 1) {w' : c'.data.2.manifold} :
    D.seam q τ = D.inr w' ↔ 0 ≤ τ ∧ w' = D.κ' (q, projIcc 0 1 zero_le_one τ) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e ▸ D.seam_of_nonneg q h⟩
  by_cases hs : 0 ≤ τ
  · rw [D.seam_of_nonneg q hs] at h
    exact ⟨hs, (D.inr_injective h).symm⟩
  exfalso
  have hneg := not_le.1 hs
  rw [D.seam_of_nonpos q hneg.le] at h
  obtain ⟨q0, hq, -⟩ := D.inl_eq_inr.1 h
  have hτ : -τ ∈ Icc (0 : ℝ) 1 := ⟨(neg_pos.2 hneg).le, (neg_le_abs _).trans h1.le⟩
  have h2 : ((q, projIcc 0 1 zero_le_one (-τ)) : y'.manifold × unitInterval) = (q0, 0) := by
    refine D.hκ.injOn ?_ ?_ (hq.trans (D.hκ.zero q0).symm)
    · change ((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem _ hτ]
      exact lt_of_le_of_lt (neg_le_abs _) h1
    · exact zero_lt_one' ℝ
  have h3 := congrArg (fun p : y'.manifold × unitInterval => (p.2 : ℝ)) h2
  change ((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ) = 0 at h3
  rw [projIcc_of_mem _ hτ] at h3
  exact (neg_pos.2 hneg).ne' h3

theorem abs_lt_of_mem_half {τ : ℝ} (h : τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : |τ| < 1 :=
  abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem injOn_seam : InjOn (fun p : y'.manifold × ℝ => D.seam p.1 p.2)
    (D.inner ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
  rintro ⟨q, τ⟩ ⟨-, hτ⟩ ⟨q', τ'⟩ ⟨-, hτ'⟩ h
  change D.seam q τ = D.seam q' τ' at h
  have key : ∀ (p : y'.manifold) (s : ℝ), s ∈ Icc (0 : ℝ) (1 / 2) →
      ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ) = s := fun _ s hs => by
    rw [projIcc_of_mem _ ⟨hs.1, hs.2.trans (by norm_num)⟩]
  have lt1 : ∀ (p : y'.manifold) (s : ℝ), s ∈ Icc (0 : ℝ) (1 / 2) →
      ((p, projIcc 0 1 zero_le_one s) : y'.manifold × unitInterval) ∈
        {p : y'.manifold × unitInterval | (p.2 : ℝ) < 1} := fun p s hs => by
    change ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ) < 1
    rw [key p s hs]
    exact lt_of_le_of_lt hs.2 (by norm_num)
  rcases le_total τ 0 with h0 | h0
  · rw [D.seam_of_nonpos q h0] at h
    obtain ⟨h1, h2⟩ := (D.seam_eq_inl (abs_lt_of_mem_half hτ')).1 h.symm
    have m : -τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
    have m' : -τ' ∈ Icc (0 : ℝ) (1 / 2) := ⟨neg_nonneg.2 h1, by linarith [hτ'.1]⟩
    have e := D.hκ.injOn (lt1 q _ m) (lt1 q' _ m') h2
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₃ := congrArg Subtype.val e₂
    change ((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ) =
      ((projIcc (0 : ℝ) 1 zero_le_one (-τ') : unitInterval) : ℝ) at e₃
    rw [key q _ m, key q _ m'] at e₃
    exact Prod.ext e₁ (neg_injective e₃)
  · rw [D.seam_of_nonneg q h0] at h
    obtain ⟨h1, h2⟩ := (D.seam_eq_inr (abs_lt_of_mem_half hτ')).1 h.symm
    have m : τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨h0, hτ.2.le⟩
    have m' : τ' ∈ Icc (0 : ℝ) (1 / 2) := ⟨h1, hτ'.2.le⟩
    have e := D.hκ'.injOn (lt1 q _ m) (lt1 q' _ m') h2
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₃ := congrArg Subtype.val e₂
    change ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ) =
      ((projIcc (0 : ℝ) 1 zero_le_one τ' : unitInterval) : ℝ) at e₃
    rw [key q _ m, key q _ m'] at e₃
    exact Prod.ext e₁ e₃

theorem isOpen_image_κ {W : Type} [TopologicalSpace W]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) W] {κ : y'.manifold × unitInterval → W}
    (hκ : ∀ q ∉ (manifoldModel (k + n)).boundary y'.manifold, ∀ τ : unitInterval,
      (τ : ℝ) < 1 → IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
        (manifoldModel (k + 1 + n)) ∞ κ (q, τ))
    {U : Set (y'.manifold × unitInterval)} (hU : IsOpen U)
    (hsub : ∀ p ∈ U, p.1 ∈ D.inner ∧ (p.2 : ℝ) < 1) : IsOpen (κ '' U) :=
  isOpen_image_of_isLocalDiffeomorphAt hU fun p hp =>
    hκ p.1 (D.notMem_boundary_of_inner (hsub p hp).1) p.2 (hsub p hp).2

theorem isOpen_image_seam {S : Set (y'.manifold × ℝ)} (hS : IsOpen S)
    (hsub : S ⊆ D.inner ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    IsOpen ((fun p : y'.manifold × ℝ => D.seam p.1 p.2) '' S) := by
  have half : ∀ τ : unitInterval, (τ : ℝ) < 1 / 2 →
      projIcc 0 1 zero_le_one (τ : ℝ) = τ := fun τ _ => projIcc_val zero_le_one τ
  refine D.isOpen_iff.2 ⟨?_, ?_⟩
  · have e : D.inl ⁻¹' ((fun p : y'.manifold × ℝ => D.seam p.1 p.2) '' S) =
        D.κ '' {p | (p.2 : ℝ) < 1 / 2 ∧ (p.1, -(p.2 : ℝ)) ∈ S} := by
      ext w
      constructor
      · rintro ⟨⟨q, τ⟩, hm, h⟩
        have hτ := (hsub hm).2
        obtain ⟨h0, rfl⟩ := (D.seam_eq_inl (abs_lt_of_mem_half hτ)).1 h
        have m : -τ ∈ Icc (0 : ℝ) 1 := ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
        have v : ((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ) = -τ := by
          rw [projIcc_of_mem _ m]
        refine ⟨(q, projIcc 0 1 zero_le_one (-τ)), ⟨?_, ?_⟩, rfl⟩
        · change ((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ) < 1 / 2
          rw [v]
          linarith [hτ.1]
        · change (q, -((projIcc (0 : ℝ) 1 zero_le_one (-τ) : unitInterval) : ℝ)) ∈ S
          rwa [v, neg_neg]
      · rintro ⟨⟨q, τ⟩, ⟨h1, h2⟩, rfl⟩
        have h0 := τ.2.1
        refine ⟨_, h2, ?_⟩
        change D.seam q (-(τ : ℝ)) = D.inl (D.κ (q, τ))
        rw [D.seam_of_nonpos q (neg_nonpos.2 h0), neg_neg, half τ h1]
    rw [e]
    refine D.isOpen_image_κ D.hκ.isLocalDiffeomorphAt ?_ fun p hp => ?_
    · exact (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
        (hS.preimage (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd).neg))
    · exact ⟨(hsub hp.2).1, lt_trans hp.1 (by norm_num)⟩
  · have e : D.inr ⁻¹' ((fun p : y'.manifold × ℝ => D.seam p.1 p.2) '' S) =
        D.κ' '' {p | (p.2 : ℝ) < 1 / 2 ∧ (p.1, (p.2 : ℝ)) ∈ S} := by
      ext w
      constructor
      · rintro ⟨⟨q, τ⟩, hm, h⟩
        have hτ := (hsub hm).2
        obtain ⟨h0, rfl⟩ := (D.seam_eq_inr (abs_lt_of_mem_half hτ)).1 h
        have m : τ ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith [hτ.2]⟩
        have v : ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ) = τ := by
          rw [projIcc_of_mem _ m]
        refine ⟨(q, projIcc 0 1 zero_le_one τ), ⟨?_, ?_⟩, rfl⟩
        · change ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ) < 1 / 2
          rw [v]
          exact hτ.2
        · change (q, ((projIcc (0 : ℝ) 1 zero_le_one τ : unitInterval) : ℝ)) ∈ S
          rwa [v]
      · rintro ⟨⟨q, τ⟩, ⟨h1, h2⟩, rfl⟩
        refine ⟨_, h2, ?_⟩
        change D.seam q (τ : ℝ) = D.inr (D.κ' (q, τ))
        rw [D.seam_of_nonneg q τ.2.1, half τ h1]
    rw [e]
    refine D.isOpen_image_κ D.hκ'.isLocalDiffeomorphAt ?_ fun p hp => ?_
    · exact (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
        (hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    · exact ⟨(hsub hp.2).1, lt_trans hp.1 (by norm_num)⟩

end GlueData

end Novikov.WallSurgery.Tori
