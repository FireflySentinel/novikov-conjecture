module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.Framed

structure RegularLevel (m n k : ℕ) where
  dom : Set (Fin m → ℝ)
  isOpen_dom : IsOpen dom
  map : (Fin m → ℝ) → (Fin k → ℝ)
  height : (Fin m → ℝ) → ℝ
  contDiffOn_map : ContDiffOn ℝ ∞ map dom
  contDiffOn_height : ContDiffOn ℝ ∞ height dom
  dim_eq : m = n + 1 + k
  isCompact : IsCompact {p | p ∈ dom ∧ map p = 0 ∧ 0 ≤ height p}
  surjective_fderiv : ∀ p ∈ dom, map p = 0 → 0 ≤ height p → Surjective (fderiv ℝ map p)
  surjective_boundary : ∀ p ∈ dom, map p = 0 → height p = 0 →
    Surjective ((fderiv ℝ map p).prod (fderiv ℝ height p))

namespace RegularLevel

variable {m n k : ℕ} (R : RegularLevel m n k)

def carrierSet : Set (Fin m → ℝ) := {p | p ∈ R.dom ∧ R.map p = 0 ∧ 0 ≤ R.height p}

abbrev Carrier : Type := R.carrierSet

instance : CompactSpace R.Carrier := isCompact_iff_compactSpace.mp R.isCompact

theorem contDiffAt_map {p : Fin m → ℝ} (hp : p ∈ R.dom) : ContDiffAt ℝ ∞ R.map p :=
  R.contDiffOn_map.contDiffAt (R.isOpen_dom.mem_nhds hp)

theorem contDiffAt_height {p : Fin m → ℝ} (hp : p ∈ R.dom) : ContDiffAt ℝ ∞ R.height p :=
  R.contDiffOn_height.contDiffAt (R.isOpen_dom.mem_nhds hp)

structure Chart where
  toFun : (Fin m → ℝ) → (Fin (n + 1) → ℝ) × (Fin k → ℝ)
  source : Set (Fin m → ℝ)
  target : Set ((Fin (n + 1) → ℝ) × (Fin k → ℝ))
  invFun : (Fin (n + 1) → ℝ) × (Fin k → ℝ) → (Fin m → ℝ)
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  source_subset : source ⊆ R.dom
  map_source : MapsTo toFun source target
  map_target : MapsTo invFun target source
  left_inv : ∀ z ∈ source, invFun (toFun z) = z
  right_inv : ∀ w ∈ target, toFun (invFun w) = w
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun source
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun target
  snd_eq : ∀ z ∈ source, (toFun z).2 = R.map z
  nonneg_iff : ∀ z ∈ source, R.map z = 0 → (0 ≤ R.height z ↔ 0 ≤ (toFun z).1 0)

theorem exists_chart_of {p : Fin m → ℝ} (hp : p ∈ R.dom) (ψ : (Fin m → ℝ) → (Fin (n + 1) → ℝ))
    (hψ : ContDiffOn ℝ ∞ ψ R.dom)
    (hbij : Bijective ((fderiv ℝ ψ p).prod (fderiv ℝ R.map p)))
    (O : Set (Fin m → ℝ)) (hO : IsOpen O) (hpO : p ∈ O)
    (hiff : ∀ z ∈ O, z ∈ R.dom → R.map z = 0 → (0 ≤ R.height z ↔ 0 ≤ ψ z 0)) :
    ∃ c : R.Chart, p ∈ c.source ∧ c.toFun = fun z => (ψ z, R.map z) := by
  set Ψ : (Fin m → ℝ) → (Fin (n + 1) → ℝ) × (Fin k → ℝ) := fun z => (ψ z, R.map z) with hΨ
  have hΨc : ContDiffOn ℝ ∞ Ψ R.dom := hψ.prodMk R.contDiffOn_map
  have hder : ∀ z ∈ R.dom, fderiv ℝ Ψ z = (fderiv ℝ ψ z).prod (fderiv ℝ R.map z) := by
    intro z hz
    exact DifferentiableAt.fderiv_prodMk
      ((hψ.contDiffAt (R.isOpen_dom.mem_nhds hz)).differentiableAt (by simp))
      ((R.contDiffAt_map hz).differentiableAt (by simp))
  have hcd : ContinuousOn (fderiv ℝ Ψ) R.dom :=
    hΨc.continuousOn_fderiv_of_isOpen R.isOpen_dom (mod_cast le_top)
  set V := R.dom ∩ fderiv ℝ Ψ ⁻¹'
    range (fun e : ((Fin m → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) => (e : ((Fin m → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)))) with hV
  have hVo : IsOpen V := hcd.isOpen_inter_preimage R.isOpen_dom ContinuousLinearEquiv.isOpen
  have hequiv : ∀ z ∈ R.dom, Bijective (fderiv ℝ Ψ z) →
      fderiv ℝ Ψ z ∈ range (fun e : ((Fin m → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) =>
        (e : ((Fin m → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)))) := by
    intro z _ h
    let l := LinearEquiv.ofBijective (fderiv ℝ Ψ z).toLinearMap h
    exact ⟨l.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hpV : p ∈ V := ⟨hp, hequiv p hp (by rw [hder p hp]; exact hbij)⟩
  obtain ⟨e₀, he₀⟩ := hpV.2
  have hstrict : HasStrictFDerivAt Ψ (e₀ : (Fin m → ℝ) →L[ℝ] _) p := by
    change (e₀ : (Fin m → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) = fderiv ℝ Ψ p at he₀
    rw [he₀]
    exact (hΨc.contDiffAt (R.isOpen_dom.mem_nhds hp)).hasStrictFDerivAt (by simp)
  set H := hstrict.toOpenPartialHomeomorph Ψ with hH
  set W := H.restrOpen (V ∩ O) (hVo.inter hO) with hW
  have hHf : (H : (Fin m → ℝ) → _) = Ψ := hstrict.toOpenPartialHomeomorph_coe
  have hWf : (W : (Fin m → ℝ) → _) = Ψ := hHf
  have hWs : W.source = H.source ∩ (V ∩ O) := H.restrOpen_source _ (hVo.inter hO)
  have hsrc : W.source ⊆ V ∩ O := by
    rw [hWs]
    exact inter_subset_right
  refine ⟨⟨Ψ, W.source, W.target, W.symm, W.open_source, W.open_target,
    fun z hz => (hsrc hz).1.1, ?_, fun w hw => W.map_target hw, ?_, ?_, ?_, ?_, fun _ _ => rfl,
    fun z hz h0 => hiff z (hsrc hz).2 (hsrc hz).1.1 h0⟩, ?_, rfl⟩
  · intro z hz
    have := W.map_source hz
    rwa [hWf] at this
  · intro z hz
    have := W.left_inv hz
    rwa [hWf] at this
  · intro w hw
    have := W.right_inv hw
    rwa [hWf] at this
  · exact hΨc.mono fun z hz => (hsrc hz).1.1
  · intro w hw
    have hz := W.map_target hw
    have hzV := (hsrc hz).1
    obtain ⟨e, he⟩ := hzV.2
    have hz' : W.symm w ∈ R.dom := hzV.1
    refine (W.contDiffAt_symm (f₀' := e) hw ?_ ?_).contDiffWithinAt
    · change (e : (Fin m → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) =
        fderiv ℝ Ψ (W.symm w) at he
      rw [he, hWf]
      exact ((hΨc.contDiffAt (R.isOpen_dom.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    · rw [hWf]
      exact hΨc.contDiffAt (R.isOpen_dom.mem_nhds hz')
  · change p ∈ W.source
    rw [hWs]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, ⟨hp, hequiv p hp
      (by rw [hder p hp]; exact hbij)⟩, hpO⟩

theorem exists_complement {j : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (A : (Fin m → ℝ) →L[ℝ] F) (hA : Surjective A)
    (hdim : m = j + finrank ℝ F) :
    ∃ L : (Fin m → ℝ) →L[ℝ] (Fin j → ℝ), Bijective (L.prod A) := by
  have hker : finrank ℝ (LinearMap.ker A.toLinearMap) = j := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, finrank_fin_fun] at h
    omega
  obtain ⟨π, hπ⟩ := (LinearMap.ker A.toLinearMap).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let e : LinearMap.ker A.toLinearMap ≃ₗ[ℝ] (Fin j → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_fin_fun])
  set L : (Fin m → ℝ) →L[ℝ] (Fin j → ℝ) := (e.toLinearMap.comp π).toContinuousLinearMap with hL
  refine ⟨L, ?_⟩
  have hinj : Injective (L.prod A) := by
    refine (injective_iff_map_eq_zero (L.prod A)).mpr fun v hv => ?_
    have h1 : L v = 0 := congrArg Prod.fst hv
    have h2 : A v = 0 := congrArg Prod.snd hv
    have h3 : π v = ⟨v, h2⟩ := DFunLike.congr_fun hπ ⟨v, h2⟩
    have h4 : e (π v) = 0 := h1
    rw [h3, LinearEquiv.map_eq_zero_iff] at h4
    exact congrArg Subtype.val h4
  refine ⟨hinj, ?_⟩
  have h : finrank ℝ (Fin m → ℝ) = finrank ℝ ((Fin j → ℝ) × F) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
    exact hdim
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (L.prod A).toLinearMap)).mp hinj

theorem exists_chart_interior {p : Fin m → ℝ} (hp : p ∈ R.dom) (h0 : R.map p = 0)
    (hh : 0 < R.height p) : ∃ c : R.Chart, p ∈ c.source ∧ 0 < (c.toFun p).1 0 := by
  obtain ⟨L, hL⟩ := exists_complement (j := n + 1) (fderiv ℝ R.map p)
    (R.surjective_fderiv p hp h0 hh.le) (by rw [finrank_fin_fun]; exact R.dim_eq)
  set ψ : (Fin m → ℝ) → (Fin (n + 1) → ℝ) := fun z => L (z - p) + 1 with hψ
  have hψc : ContDiff ℝ ∞ ψ := (L.contDiff.comp (contDiff_id.sub contDiff_const)).add
    contDiff_const
  have hψd : fderiv ℝ ψ p = L := by
    have h : HasFDerivAt ψ L p := by
      have h1 := L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.add_const 1
    exact h.fderiv
  have hψp : ψ p 0 = 1 := by simp [hψ]
  set O := R.dom ∩ R.height ⁻¹' Ioi 0 ∩ {z | 0 < ψ z 0} with hO
  have hOo : IsOpen O := (R.contDiffOn_height.continuousOn.isOpen_inter_preimage R.isOpen_dom
    isOpen_Ioi).inter (isOpen_lt continuous_const ((continuous_apply 0).comp hψc.continuous))
  have hpO : p ∈ O := ⟨⟨hp, hh⟩, show 0 < ψ p 0 by rw [hψp]; exact one_pos⟩
  obtain ⟨c, hc, hcp⟩ := R.exists_chart_of hp ψ hψc.contDiffOn (by rw [hψd]; exact hL) O hOo hpO
    fun z hz _ _ => iff_of_true (show 0 < R.height z from hz.1.2).le (show 0 < ψ z 0 from hz.2).le
  refine ⟨c, hc, ?_⟩
  rw [hcp]
  change 0 < ψ p 0
  rw [hψp]
  exact one_pos

theorem exists_chart_boundary {p : Fin m → ℝ} (hp : p ∈ R.dom) (h0 : R.map p = 0)
    (hh : R.height p = 0) :
    ∃ c : R.Chart, p ∈ c.source ∧ (c.toFun p).1 0 = 0 := by
  set A := (fderiv ℝ R.map p).prod (fderiv ℝ R.height p) with hA
  obtain ⟨L, hL⟩ := exists_complement (j := n) A (R.surjective_boundary p hp h0 hh)
    (by rw [finrank_prod, finrank_fin_fun, finrank_self]; have := R.dim_eq; omega)
  set ψ : (Fin m → ℝ) → (Fin (n + 1) → ℝ) := fun z => Fin.cons (R.height z) (L (z - p)) with hψ
  have hψc : ContDiffOn ℝ ∞ ψ R.dom := by
    refine contDiffOn_pi.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact R.contDiffOn_height
    · change ContDiffOn ℝ ∞ (fun z => L (z - p) j) R.dom
      exact (contDiff_pi.mp (L.contDiff.comp (contDiff_id.sub contDiff_const)) j).contDiffOn
  set D : (Fin m → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.pi
    (Fin.cons (fderiv ℝ R.height p) fun j => (ContinuousLinearMap.proj j).comp L) with hD
  have hψd : HasFDerivAt ψ D p := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · change HasFDerivAt R.height (fderiv ℝ R.height p) p
      exact ((R.contDiffAt_height hp).differentiableAt (by simp)).hasFDerivAt
    · change HasFDerivAt (fun z => L (z - p) j) ((ContinuousLinearMap.proj j).comp L) p
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        L).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
  have hbij : Bijective ((fderiv ℝ ψ p).prod (fderiv ℝ R.map p)) := by
    have hinj : Injective (D.prod (fderiv ℝ R.map p)) := by
      refine (injective_iff_map_eq_zero (D.prod (fderiv ℝ R.map p))).mpr fun v hv => ?_
      have h1 : D v = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ R.map p v = 0 := congrArg Prod.snd hv
      have h3 : fderiv ℝ R.height p v = 0 := congrFun h1 0
      have h4 : L v = 0 := funext fun j => congrFun h1 j.succ
      refine hL.1 ?_
      rw [map_zero]
      exact Prod.ext h4 (Prod.ext h2 h3)
    rw [hψd.fderiv]
    have h : finrank ℝ (Fin m → ℝ) = finrank ℝ ((Fin (n + 1) → ℝ) × (Fin k → ℝ)) := by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
      exact R.dim_eq
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
      (f := (D.prod (fderiv ℝ R.map p)).toLinearMap)).mp hinj⟩
  obtain ⟨c, hc, hcp⟩ := R.exists_chart_of hp ψ hψc hbij univ isOpen_univ (mem_univ _)
    fun _ _ _ _ => Iff.rfl
  exact ⟨c, hc, by rw [hcp]; exact hh⟩

theorem exists_chartAt (p : R.Carrier) :
    ∃ c : R.Chart, p.1 ∈ c.source ∧ ((c.toFun p.1).1 0 = 0 ↔ R.height p.1 = 0) := by
  rcases eq_or_lt_of_le p.2.2.2 with h | h
  · obtain ⟨c, hc, h0⟩ := R.exists_chart_boundary p.2.1 p.2.2.1 h.symm
    exact ⟨c, hc, iff_of_true h0 h.symm⟩
  · obtain ⟨c, hc, h0⟩ := R.exists_chart_interior p.2.1 p.2.2.1 h
    exact ⟨c, hc, iff_of_false h0.ne' h.ne'⟩

theorem mem_of_mem_target {c : R.Chart} {w : Fin (n + 1) → ℝ}
    (hw : (w, (0 : Fin k → ℝ)) ∈ c.target) (h0 : 0 ≤ w 0) : c.invFun (w, 0) ∈ R.carrierSet := by
  have hs := c.map_target hw
  have hr := c.right_inv _ hw
  have hm : R.map (c.invFun (w, 0)) = 0 := by
    rw [← c.snd_eq _ hs, hr]
  refine ⟨c.source_subset hs, hm, (c.nonneg_iff _ hs hm).mpr ?_⟩
  rw [hr]
  exact h0

theorem nonneg_of_mem {c : R.Chart} {z : Fin m → ℝ} (hz : z ∈ c.source) (h : z ∈ R.carrierSet) :
    0 ≤ (c.toFun z).1 0 :=
  (c.nonneg_iff z hz h.2.1).mp h.2.2

theorem toFun_eq_of_mem {c : R.Chart} {z : Fin m → ℝ} (hz : z ∈ c.source) (h : z ∈ R.carrierSet) :
    c.toFun z = ((c.toFun z).1, 0) :=
  Prod.ext rfl ((c.snd_eq z hz).trans h.2.1)

open Classical in
def halfInv (c : R.Chart) (p : R.Carrier) (w : ManifoldHalfSpace (n + 1)) : R.Carrier :=
  if h : (w.1, (0 : Fin k → ℝ)) ∈ c.target then
    ⟨c.invFun (w.1, 0), R.mem_of_mem_target h (w.2 0 (Fin.val_zero _))⟩ else p

theorem halfInv_val {c : R.Chart} {p : R.Carrier} {w : ManifoldHalfSpace (n + 1)}
    (hw : (w.1, (0 : Fin k → ℝ)) ∈ c.target) : (R.halfInv c p w).1 = c.invFun (w.1, 0) := by
  classical
  exact congrArg Subtype.val (dite_eq_left hw)

def halfChart (c : R.Chart) (p : R.Carrier) :
    OpenPartialHomeomorph R.Carrier (ManifoldHalfSpace (n + 1)) where
  toFun z := ⟨fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i,
    fun i hi => by simp [hi]⟩
  invFun := R.halfInv c p
  source := Subtype.val ⁻¹' c.source
  target := {w | (w.1, (0 : Fin k → ℝ)) ∈ c.target}
  map_source' z hz := by
    have e : (fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i) =
        (c.toFun z.1).1 := by
      funext i
      split_ifs with h
      · obtain rfl : i = 0 := Fin.ext h
        exact max_eq_left (R.nonneg_of_mem hz z.2)
      · rfl
    change ((fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i),
      (0 : Fin k → ℝ)) ∈ c.target
    rw [e, ← R.toFun_eq_of_mem hz z.2]
    exact c.map_source hz
  map_target' w hw := by
    change (R.halfInv c p w).1 ∈ c.source
    rw [R.halfInv_val hw]
    exact c.map_target hw
  left_inv' z hz := by
    have e : (fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i) =
        (c.toFun z.1).1 := by
      funext i
      split_ifs with h
      · obtain rfl : i = 0 := Fin.ext h
        exact max_eq_left (R.nonneg_of_mem hz z.2)
      · rfl
    have h : ((fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i),
        (0 : Fin k → ℝ)) ∈ c.target := by
      rw [e, ← R.toFun_eq_of_mem hz z.2]
      exact c.map_source hz
    refine Subtype.ext ((R.halfInv_val h).trans ?_)
    change c.invFun ((fun i => if i.val = 0 then max ((c.toFun z.1).1 i) 0
      else (c.toFun z.1).1 i), 0) = z.1
    rw [e, ← R.toFun_eq_of_mem hz z.2, c.left_inv _ hz]
  right_inv' w hw := by
    refine Subtype.ext (funext fun i => ?_)
    have e : (R.halfInv c p w).1 = c.invFun (w.1, 0) := R.halfInv_val hw
    change (if i.val = 0 then max ((c.toFun (R.halfInv c p w).1).1 i) 0
      else (c.toFun (R.halfInv c p w).1).1 i) = w.1 i
    rw [e, c.right_inv _ hw]
    split_ifs with h
    · exact max_eq_left (w.2 i h)
    · rfl
  open_source := c.isOpen_source.preimage continuous_subtype_val
  open_target := c.isOpen_target.preimage (continuous_subtype_val.prodMk continuous_const)
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : R.Carrier => (c.toFun z.1).1) (Subtype.val ⁻¹' c.source) :=
      continuous_fst.comp_continuousOn (c.contDiffOn_toFun.continuousOn.comp
        continuous_subtype_val.continuousOn fun _ hz => hz)
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (continuousOn_pi.mpr fun i => ?_)
    change ContinuousOn (fun z : R.Carrier =>
      if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i) _
    split_ifs
    · exact ContinuousOn.sup (continuousOn_pi.mp h i) continuousOn_const
    · exact continuousOn_pi.mp h i
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    refine (c.contDiffOn_invFun.continuousOn.comp
      (continuous_subtype_val.prodMk continuous_const).continuousOn fun w hw => hw).congr
        fun w hw => ?_
    exact R.halfInv_val hw

theorem halfChart_apply {c : R.Chart} {p z : R.Carrier}
    (hz : z.1 ∈ c.source) : (R.halfChart c p z).1 = (c.toFun z.1).1 := by
  funext i
  change (if i.val = 0 then max ((c.toFun z.1).1 i) 0 else (c.toFun z.1).1 i) = _
  split_ifs with h
  · obtain rfl : i = 0 := Fin.ext h
    exact max_eq_left (R.nonneg_of_mem hz z.2)
  · rfl

theorem halfChart_symm_apply {c : R.Chart} {p : R.Carrier}
    {w : ManifoldHalfSpace (n + 1)} (hw : w ∈ (R.halfChart c p).target) :
    ((R.halfChart c p).symm w).1 = c.invFun (w.1, 0) :=
  R.halfInv_val hw

def chartData (p : R.Carrier) : R.Chart := (R.exists_chartAt p).choose

theorem mem_chartData (p : R.Carrier) : p.1 ∈ (R.chartData p).source :=
  (R.exists_chartAt p).choose_spec.1

instance : ChartedSpace (ManifoldHalfSpace (n + 1)) R.Carrier where
  atlas := range fun p => R.halfChart (R.chartData p) p
  chartAt p := R.halfChart (R.chartData p) p
  mem_chart_source p := R.mem_chartData p
  chart_mem_atlas p := mem_range_self p

theorem chartAt_eq (p : R.Carrier) : chartAt (ManifoldHalfSpace (n + 1)) p =
    R.halfChart (R.chartData p) p := rfl

instance : IsManifold (manifoldModel (n + 1)) ∞ R.Carrier := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  set c := R.chartData p
  set d := R.chartData q
  set e := R.halfChart c p with he
  set f := R.halfChart d q with hf
  set S := (manifoldModel (n + 1)).symm ⁻¹' (e.symm.trans f).source ∩
    range (manifoldModel (n + 1)) with hS
  have hmem : ∀ v ∈ S, ∃ w : ManifoldHalfSpace (n + 1), w.1 = v ∧ w ∈ e.target ∧
      e.symm w ∈ f.source := by
    rintro v ⟨hv, ⟨w, rfl⟩⟩
    rw [mem_preimage, (manifoldModel (n + 1)).left_inv] at hv
    exact ⟨w, rfl, hv.1, hv.2⟩
  have key : ∀ v ∈ S, (v, (0 : Fin k → ℝ)) ∈ c.target ∧ c.invFun (v, 0) ∈ d.source ∧
      ((manifoldModel (n + 1)) ∘ (e.symm.trans f) ∘ (manifoldModel (n + 1)).symm) v =
        (d.toFun (c.invFun (v, 0))).1 := by
    intro v hv
    obtain ⟨w, rfl, hwt, hws⟩ := hmem v hv
    have h1 : (e.symm w).1 = c.invFun (w.1, 0) := R.halfChart_symm_apply hwt
    have h2 : (e.symm w).1 ∈ d.source := hws
    refine ⟨hwt, h1 ▸ h2, ?_⟩
    have h3 : (manifoldModel (n + 1)).symm w.1 = w := (manifoldModel (n + 1)).left_inv w
    change (f (e.symm ((manifoldModel (n + 1)).symm w.1))).1 = _
    rw [h3, ← h1]
    exact R.halfChart_apply h2
  have hinv : ContDiffOn ℝ ∞ (fun v => c.invFun (v, 0)) S :=
    c.contDiffOn_invFun.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun v hv => (key v hv).1
  refine ContDiffOn.congr ?_ fun v hv => (key v hv).2.2
  exact contDiff_fst.comp_contDiffOn
    (d.contDiffOn_toFun.comp hinv fun v hv => (key v hv).2.1)

theorem isBoundaryPoint_iff (p : R.Carrier) :
    p ∈ (manifoldModel (n + 1)).boundary R.Carrier ↔ R.height p.1 = 0 := by
  have hr : range (manifoldModel (n + 1)) = Function.eval (0 : Fin (n + 1)) ⁻¹' Ici 0 := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2 0 rfl
    · intro h
      refine ⟨⟨v, fun i hi => ?_⟩, rfl⟩
      obtain rfl : i = 0 := Fin.ext hi
      exact h
  have hfr : frontier (range (manifoldModel (n + 1))) =
      Function.eval (0 : Fin (n + 1)) ⁻¹' {0} := by
    have ho : IsOpenMap (Function.eval (0 : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ) :=
      isOpenMap_eval 0
    rw [hr, ← ho.preimage_frontier_eq_frontier_preimage (continuous_apply 0), frontier_Ici]
  have h := (R.exists_chartAt p).choose_spec.2
  change (extChartAt (manifoldModel (n + 1)) p p) ∈ frontier (range (manifoldModel (n + 1))) ↔ _
  rw [hfr]
  have e : extChartAt (manifoldModel (n + 1)) p p = ((R.chartData p).toFun p.1).1 :=
    R.halfChart_apply (c := R.chartData p) (p := p) (z := p) (R.mem_chartData p)
  rw [mem_preimage, e, mem_singleton_iff]
  exact h

def toCompactManifold : SmoothCobordism.CompactManifold.{0} (manifoldModel (n + 1)) where
  carrier := R.Carrier

end RegularLevel

end Novikov.HomotopySphere.Framed
