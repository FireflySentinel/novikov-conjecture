module

public import Novikov.WallSurgery.Normal.Glue
public import Novikov.HomotopySphere.ProductModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u

open SmoothCobordism (cobordismModel CompactManifold SurgeryTube Surgery HandleSphere openUnitBall
  handleCollar IsSmoothOpenEmbedding contMDiffAt_of_comp_isLocalDiffeomorphAt)
open HomotopySphere (timeCoordinate)

section Exp

def rechartedDiffeomorph {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I : ModelWithCorners ℝ E H} (κ : ModelEmbedding I₀ I)
    (N : Type u) [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold I₀ ∞ N] :
    Diffeomorph I₀ I N (Recharted κ N) ∞ where
  toEquiv := ⟨toRecharted κ N, ofRecharted κ N, fun _ => rfl, fun _ => rfl⟩
  contMDiff_toFun := contMDiff_toRecharted κ N
  contMDiff_invFun := contMDiff_ofRecharted κ N

def halfExp (k : ℕ) : OpenPartialHomeomorph ((Fin k → ℝ) × ℝ) (ManifoldHalfSpace (k + 1)) where
  toFun p := ⟨Fin.cons (Real.exp p.2) p.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact (Real.exp_pos _).le⟩
  invFun y := (Fin.tail y.1, Real.log (y.1 0))
  source := univ
  target := {y | 0 < y.1 0}
  map_source' p _ := Real.exp_pos p.2
  map_target' _ _ := mem_univ _
  left_inv' p _ := Prod.ext (by rfl) (Real.log_exp p.2)
  right_inv' y hy := by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Real.exp_log hy
    · rfl
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  continuousOn_toFun := (Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
    (Real.continuous_exp.comp continuous_snd) continuous_fst) _).continuousOn
  continuousOn_invFun := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuous_pi fun i => (continuous_apply i.succ).comp
        continuous_subtype_val).continuousOn
    · exact ((continuous_apply 0).comp continuous_subtype_val).continuousOn.log fun y hy => hy.ne'

def lineExp : OpenPartialHomeomorph ℝ (EuclideanHalfSpace 1) where
  toFun t := ⟨timeCoordinate (Real.exp t), (Real.exp_pos t).le⟩
  invFun y := Real.log (y.1 0)
  source := univ
  target := {y | 0 < y.1 0}
  map_source' t _ := Real.exp_pos t
  map_target' _ _ := mem_univ _
  left_inv' t _ := Real.log_exp t
  right_inv' y hy := by
    refine Subtype.ext ?_
    change timeCoordinate (Real.exp (Real.log (y.1 0))) = y.1
    rw [Real.exp_log hy]
    exact HomotopySphere.timeCoordinate_apply_zero y.1
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => Real.continuous_exp)) _).continuousOn
  continuousOn_invFun := ((PiLp.continuous_apply 2 _ 0).comp
    continuous_subtype_val).continuousOn.log fun y hy => hy.ne'

variable {q m k : ℕ}

def splitDim (h : q + m = k + 1) :
    (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] ((Fin k → ℝ) × ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_fin_fun, finrank_self, h])

theorem contMDiff_toModel :
    ContMDiff ((𝓡 q).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) ∞
      ((𝓡 q).prod (𝓡 m)) :=
  ((𝓡 q).prod (𝓡 m)).contMDiff

theorem contMDiff_ofModel :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) ((𝓡 q).prod (𝓡 m)) ∞
      ((𝓡 q).prod (𝓡 m)).symm := by
  rw [← contMDiffOn_univ, ← ModelWithCorners.range_eq_univ ((𝓡 q).prod (𝓡 m))]
  exact ((𝓡 q).prod (𝓡 m)).contMDiffOn_symm

def newEmbedding (h : q + m = k + 1) :
    ModelEmbedding ((𝓡 q).prod (𝓡 m)) (manifoldModel (k + 1)) where
  toOpenPartialHomeomorph := show OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) (ManifoldHalfSpace (k + 1)) from
    (splitDim h).toHomeomorph.toOpenPartialHomeomorph.trans (halfExp k)
  source_eq := by
    change (univ : Set _) ∩ _ ⁻¹' (univ : Set _) = univ
    rw [preimage_univ, inter_univ]
  smooth p := by
    refine contMDiffAt_of_model (manifoldModel (k + 1)) ?_
    have hL : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m) =>
        (Fin.cons (Real.exp (splitDim h p).2) (splitDim h p).1 : Fin (k + 1) → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Real.contDiff_exp.comp (contDiff_snd.comp (splitDim h).contDiff)
      · exact (contDiff_pi.1 contDiff_id j).comp (contDiff_fst.comp (splitDim h).contDiff)
    exact (hL.contMDiff.comp contMDiff_toModel).contMDiffAt
  smooth_symm y hy := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hpos : 0 < y.1 0 := hy.1
    have hI : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (fun z : ManifoldHalfSpace (k + 1) => z.1) y := (manifoldModel (k + 1)).contMDiff.contMDiffAt
    have hf : ContDiffAt ℝ ∞ (fun v : Fin (k + 1) → ℝ =>
        (splitDim h).symm (Fin.tail v, Real.log (v 0))) y.1 := by
      refine (splitDim h).symm.contDiff.contDiffAt.comp _ (ContDiffAt.prodMk ?_ ?_)
      · exact (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ).contDiffAt
      · exact (contDiff_pi.1 contDiff_id 0).contDiffAt.log hpos.ne'
    exact contMDiff_ofModel.contMDiffAt.comp y (hf.contMDiffAt.comp y hI)

end Exp

section Sphere

theorem contMDiff_coe_handleSphere (q : ℕ) :
    ContMDiff (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞
      ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) := by
  cases q with
  | zero => exact fun x => isEmptyElim x
  | succ p =>
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact (contMDiff_coe_sphere (n := p) (E := EuclideanSpace ℝ (Fin (p + 1))) (m := ∞) :)

end Sphere

section Tube

variable {k q m : ℕ} {V : CompactManifold.{u} (manifoldModel (k + 1))} (T : SurgeryTube V q m)

theorem tube_injective : Injective T.toFun := T.isSmoothOpenEmbedding.isOpenEmbedding.injective

theorem tube_mem_core {s : HandleSphere q} {v : EuclideanSpace ℝ (Fin (m + 1))} :
    T.toFun (s, v) ∈ T.core ↔ v = 0 := by
  refine ⟨?_, fun h => h ▸ ⟨s, rfl⟩⟩
  rintro ⟨a, ha⟩
  exact (congrArg Prod.snd (tube_injective T ha)).symm

abbrev NewPiece (h : q + m = k + 1) : Type :=
  Recharted (newEmbedding h) (openUnitBall q × HandleSphere (m + 1))

def SurgeryRel (h : q + m = k + 1) (a : T.complement) (b : NewPiece h) : Prop :=
  let c : openUnitBall q × HandleSphere (m + 1) := ofRecharted _ _ b
  ∃ s : HandleSphere q, (c.1 : EuclideanSpace ℝ (Fin q)) =
      ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
    (a : V) = T.toFun (s, ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ •
      (c.2 : EuclideanSpace ℝ (Fin (m + 1))))

variable {T} (h : q + m = k + 1)

theorem SurgeryRel.norm_ne_zero {a : T.complement} {b : NewPiece h} (hab : SurgeryRel T h a b) :
    ‖((ofRecharted _ _ b : openUnitBall q × HandleSphere (m + 1)).1 :
      EuclideanSpace ℝ (Fin q))‖ ≠ 0 := by
  obtain ⟨s, _, ha⟩ := hab
  intro h0
  rw [h0, zero_smul] at ha
  exact a.2 (ha ▸ (tube_mem_core T).2 rfl)

variable (T)

theorem isSmoothMatching_surgery : IsSmoothMatching (manifoldModel (k + 1)) (SurgeryRel T h) where
  right_unique := by
    intro a b b' hb hb'
    have hr := hb.norm_ne_zero h
    obtain ⟨s, hx, ha⟩ := hb
    obtain ⟨s', hx', ha'⟩ := hb'
    obtain ⟨hs, hv⟩ := Prod.ext_iff.1 (tube_injective T (ha.symm.trans ha'))
    dsimp only at hs hv
    have hr' := eq_of_smul_handleSphere (norm_nonneg _) (norm_nonneg _) hv
    rw [← hr'] at hv hx'
    change (show openUnitBall q × HandleSphere (m + 1) from b) =
      (show openUnitBall q × HandleSphere (m + 1) from b')
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (smul_right_injective _ hr hv))
    exact hx.trans (hs ▸ hx'.symm)
  left_unique := by
    intro a a' b ha ha'
    have hr := ha.norm_ne_zero h
    obtain ⟨s, hx, ha⟩ := ha
    obtain ⟨s', hx', ha'⟩ := ha'
    have hs : s = s' := Subtype.ext (smul_right_injective _ hr (hx.symm.trans hx'))
    exact Subtype.ext (ha.trans (hs ▸ ha'.symm))
  isClosed := by
    let Z : Set ((T.complement × NewPiece h) × HandleSphere q) :=
      {p | ((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).1 :
            EuclideanSpace ℝ (Fin q)) =
          ‖((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).1 :
            EuclideanSpace ℝ (Fin q))‖ • (p.2 : EuclideanSpace ℝ (Fin q))} ∩
      {p | (p.1.1 : V) = T.toFun (p.2,
          ‖((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).1 :
            EuclideanSpace ℝ (Fin q))‖ •
          ((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).2 :
            EuclideanSpace ℝ (Fin (m + 1))))}
    have hx : Continuous fun p : (T.complement × NewPiece h) × HandleSphere q =>
        ((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).1 :
          EuclideanSpace ℝ (Fin q)) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (show Continuous fun p : (T.complement × NewPiece h) × HandleSphere q =>
          (show openUnitBall q × HandleSphere (m + 1) from p.1.2) from
            continuous_snd.comp continuous_fst))
    have hy : Continuous fun p : (T.complement × NewPiece h) × HandleSphere q =>
        ((ofRecharted _ _ p.1.2 : openUnitBall q × HandleSphere (m + 1)).2 :
          EuclideanSpace ℝ (Fin (m + 1))) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (show Continuous fun p : (T.complement × NewPiece h) × HandleSphere q =>
          (show openUnitBall q × HandleSphere (m + 1) from p.1.2) from
            continuous_snd.comp continuous_fst))
    have hZ : IsClosed Z :=
      (isClosed_eq hx (hx.norm.smul (continuous_subtype_val.comp continuous_snd))).inter
        (isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
          (T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
            (continuous_snd.prodMk (hx.norm.smul hy))))
    have e : {p : T.complement × NewPiece h | SurgeryRel T h p.1 p.2} = Prod.fst '' Z := by
      ext p
      constructor
      · rintro ⟨s, h₁, h₂⟩
        exact ⟨(p, s), ⟨h₁, h₂⟩, rfl⟩
      · rintro ⟨⟨p', s⟩, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨s, h₁, h₂⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hZ
  extendLeft := by
    intro a b hab
    have hr := hab.norm_ne_zero h
    obtain ⟨s, hx, ha⟩ := hab
    set c : openUnitBall q × HandleSphere (m + 1) := ofRecharted _ _ b with hc
    set r : ℝ := ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ with hrdef
    set v₀ : EuclideanSpace ℝ (Fin (m + 1)) := r • (c.2 : EuclideanSpace ℝ (Fin (m + 1))) with hv₀
    have hv₀0 : v₀ ≠ 0 := smul_ne_zero hr (Metric.ne_of_mem_sphere c.2.2 one_ne_zero)
    have hl := T.isSmoothOpenEmbedding.isLocalDiffeomorph (s, v₀)
    set inv := hl.localInverse with hinv
    have hinva : inv (a : V) = (s, v₀) := by
      rw [ha]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hsm : ContMDiffAt (manifoldModel (k + 1)) ((𝓡 (q - 1)).prod (𝓡 (m + 1))) ∞
        (fun a' : T.complement => inv (a' : V)) a := by
      have h₁ : ContMDiffAt (manifoldModel (k + 1)) ((𝓡 (q - 1)).prod (𝓡 (m + 1))) ∞ inv
          (a : V) := by
        rw [ha]
        exact hl.contMDiffOn_localInverse.contMDiffAt
          (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
      exact h₁.comp a contMDiff_subtype_val.contMDiffAt
    let X : T.complement → EuclideanSpace ℝ (Fin q) := fun a' =>
      ‖(inv (a' : V)).2‖ • ((inv (a' : V)).1 : EuclideanSpace ℝ (Fin q))
    have hv : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun a' : T.complement => (inv (a' : V)).2) a := contMDiffAt_snd.comp a hsm
    have hnorm : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ) ∞
        (fun a' : T.complement => ‖(inv (a' : V)).2‖) a := by
      have h₁ : ContDiffAt ℝ ∞ (norm : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (inv (a : V)).2 :=
        contDiffAt_norm ℝ (by rw [hinva]; exact hv₀0)
      exact h₁.contMDiffAt.comp a hv
    have hX : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ X a :=
      hnorm.smul ((contMDiff_coe_handleSphere q).contMDiffAt.comp a (contMDiffAt_fst.comp a hsm))
    have hva : ‖v₀‖ = r := by
      rw [hv₀, norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
    have hXa : X a = c.1 := by
      change ‖(inv (a : V)).2‖ • ((inv (a : V)).1 : EuclideanSpace ℝ (Fin q)) = _
      rw [hinva, hva]
      exact hx.symm
    have hXmem : X a ∈ openUnitBall q := hXa ▸ c.1.2
    have : ∀ y, Decidable (X y ∈ openUnitBall q) := fun _ => Classical.dec _
    let g₀ : T.complement → openUnitBall q × HandleSphere (m + 1) := fun a' =>
      (liftTo (openUnitBall q) c.1 X a', normalizeTo c.2 (inv (a' : V)).2)
    have hg₀ : ContMDiffAt (manifoldModel (k + 1)) ((𝓡 q).prod (𝓡 m)) ∞ g₀ a := by
      refine (contMDiffAt_liftTo _ _ hX hXmem).prodMk ?_
      have h₁ := contMDiffAt_normalizeTo c.2 (x := (inv (a : V)).2) (by rw [hinva]; exact hv₀0)
      exact h₁.comp a hv
    refine ⟨fun a' => toRecharted (newEmbedding h) _ (g₀ a'),
      (contMDiff_toRecharted _ _ (g₀ a)).comp a hg₀, ?_⟩
    have hright : ∀ᶠ a' : T.complement in 𝓝 a, T.toFun (inv (a' : V)) = a' := by
      have h₁ : ∀ᶠ y in 𝓝 (a : V), T.toFun (inv y) = y := by
        rw [ha]
        exact hl.localInverse_eventuallyEq_right
      exact continuous_subtype_val.continuousAt.eventually h₁
    filter_upwards [hright, eventually_liftTo (openUnitBall q) c.1 hX.continuousAt hXmem]
      with a' h₁ h₂
    set w := inv (a' : V) with hw
    have hw0 : w.2 ≠ 0 := fun h0 => a'.2 (by
      rw [← h₁, show w = (w.1, 0) from Prod.ext rfl h0]
      exact (tube_mem_core T).2 rfl)
    have hXn : ‖X a'‖ = ‖w.2‖ := by
      change ‖‖w.2‖ • (w.1 : EuclideanSpace ℝ (Fin q))‖ = _
      rw [norm_smul, norm_coe_handleSphere, mul_one, norm_norm]
    have h₃ : ((g₀ a').1 : EuclideanSpace ℝ (Fin q)) = X a' := h₂
    refine ⟨w.1, ?_, ?_⟩
    · change ((g₀ a').1 : EuclideanSpace ℝ (Fin q)) =
        ‖((g₀ a').1 : EuclideanSpace ℝ (Fin q))‖ • (w.1 : EuclideanSpace ℝ (Fin q))
      rw [h₃, hXn]
    · change (a' : V) = T.toFun (w.1, ‖((g₀ a').1 : EuclideanSpace ℝ (Fin q))‖ •
        (normalizeTo c.2 w.2 : EuclideanSpace ℝ (Fin (m + 1))))
      rw [h₃, hXn, norm_smul_normalizeTo]
      exact h₁.symm
  extendRight := by
    intro a b hab
    have hr := hab.norm_ne_zero h
    obtain ⟨s, hx, ha⟩ := hab
    set c : openUnitBall q × HandleSphere (m + 1) := ofRecharted _ _ b with hc
    have hx0 : (c.1 : EuclideanSpace ℝ (Fin q)) ≠ 0 := norm_ne_zero_iff.1 hr
    let X : openUnitBall q × HandleSphere (m + 1) → EuclideanSpace ℝ (Fin q) := fun d => d.1
    let G : openUnitBall q × HandleSphere (m + 1) → V := fun d =>
      T.toFun (normalizeTo s (X d), ‖X d‖ • (d.2 : EuclideanSpace ℝ (Fin (m + 1))))
    have hX : ContMDiffAt ((𝓡 q).prod (𝓡 m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ X c :=
      (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt
    have hnorm : ContMDiffAt ((𝓡 q).prod (𝓡 m)) 𝓘(ℝ) ∞ (fun d => ‖X d‖) c :=
      (contDiffAt_norm ℝ hx0 : ContDiffAt ℝ ∞ norm (X c)).contMDiffAt.comp c hX
    have hsn : normalizeTo s (X c) = s := by
      change normalizeTo s (c.1 : EuclideanSpace ℝ (Fin q)) = s
      conv_lhs => rw [hx]
      exact normalizeTo_smul s s (lt_of_le_of_ne (norm_nonneg _) hr.symm)
    have hG : ContMDiffAt ((𝓡 q).prod (𝓡 m)) (manifoldModel (k + 1)) ∞ G c := by
      refine T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.contMDiffAt.comp c
        (ContMDiffAt.prodMk ?_ (hnorm.smul ?_))
      · exact (contMDiffAt_normalizeTo s (x := X c) hx0).comp c hX
      · exact ((contMDiff_coe_handleSphere (m + 1)).comp contMDiff_snd).contMDiffAt
    have hGa : G c = (a : V) := by
      change T.toFun (normalizeTo s (X c), _) = _
      rw [hsn, ha]
    have hGmem : G c ∈ T.complement := hGa ▸ a.2
    have : ∀ d, Decidable (G d ∈ T.complement) := fun _ => Classical.dec _
    refine ⟨fun b' => liftTo T.complement a G (ofRecharted _ _ b'), ?_, ?_⟩
    · exact (contMDiffAt_liftTo _ _ hG hGmem).comp b (contMDiff_ofRecharted _ _ b)
    · have h₁ : ∀ᶠ d in 𝓝 c, X d ≠ 0 := hX.continuousAt.eventually (isOpen_ne.mem_nhds hx0)
      have h₂ := eventually_liftTo T.complement a hG.continuousAt hGmem
      have h₃ : ∀ᶠ b' : NewPiece h in 𝓝 b,
          X (ofRecharted _ _ b') ≠ 0 ∧ (liftTo T.complement a G (ofRecharted _ _ b') : V) =
            G (ofRecharted _ _ b') :=
        (contMDiff_ofRecharted (newEmbedding h) _).continuous.continuousAt.eventually (h₁.and h₂)
      filter_upwards [h₃] with b' hb'
      set d : openUnitBall q × HandleSphere (m + 1) := ofRecharted _ _ b' with hd
      refine ⟨normalizeTo s (X d), (norm_smul_normalizeTo s (X d)).symm, ?_⟩
      exact hb'.2

theorem exists_surgery :
    ∃ W : CompactManifold.{u} (manifoldModel (k + 1)), Nonempty (Surgery T W) := by
  have h : q + m = k + 1 := T.dim_eq
  have hM := isSmoothMatching_surgery T h
  obtain ⟨cs, hsm, hl, hr⟩ := exists_isManifold_glued hM
  have ho := hM.isOpenMatching
  have h2 := t2Space_glued hM.toIsPartialMatching ho hM.isClosed
  have hsc := secondCountableTopology_glued hM.toIsPartialMatching ho
  set e := T.toFun with he
  have hopen : IsOpen (e '' (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2))) :=
    T.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  set K : Set T.complement := Subtype.val ⁻¹'
    (e '' (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2)))ᶜ with hK
  have hKc : IsCompact K := by
    refine IsInducing.subtypeVal.isCompact_preimage' hopen.isClosed_compl.isCompact fun y hy => ?_
    rw [Subtype.range_coe]
    rintro ⟨a, rfl⟩
    exact hy ⟨(a, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, rfl⟩
  set L : Set (NewPiece h) := (show Set (openUnitBall q × HandleSphere (m + 1)) from
    (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 / 2)) ×ˢ univ) with hL
  have hLc : IsCompact L := by
    refine (show IsCompact ((Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 / 2) :
      Set (openUnitBall q)) ×ˢ (univ : Set (HandleSphere (m + 1)))) from
        IsCompact.prod ?_ isCompact_univ)
    refine IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) fun y hy => ?_
    rw [Subtype.range_coe]
    exact closedBall_subset_ball (by norm_num) hy
  have hcomp : CompactSpace (Glued hM.toIsPartialMatching) := by
    refine compactSpace_glued hM.toIsPartialMatching hKc hLc fun z _ => ?_
    have hz : z ∈ range (glueInl hM.toIsPartialMatching) ∪
        range (glueInr hM.toIsPartialMatching) :=
      range_glueInl_union_range_glueInr hM.toIsPartialMatching ▸ mem_univ z
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ K
      · exact Or.inl (mem_image_of_mem _ ha)
      obtain ⟨⟨s, v⟩, ⟨_, hv⟩, hav⟩ := not_not.1 ha
      rw [mem_ball_zero_iff] at hv
      have hv0 : v ≠ 0 := fun h0 => a.2 (hav ▸ h0 ▸ (tube_mem_core T).2 rfl)
      have hx : ‖‖v‖ • (s : EuclideanSpace ℝ (Fin q))‖ = ‖v‖ := by
        rw [norm_smul, norm_coe_handleSphere, mul_one, norm_norm]
      have hxm : ‖v‖ • (s : EuclideanSpace ℝ (Fin q)) ∈ openUnitBall q :=
        mem_ball_zero_iff.2 (by rw [hx]; linarith)
      have hsph : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
      set b : openUnitBall q × HandleSphere (m + 1) := (⟨_, hxm⟩, ⟨_, hsph⟩) with hb
      refine Or.inr ⟨toRecharted (newEmbedding h) _ b, ?_, ?_⟩
      · exact ⟨mem_closedBall_zero_iff.2 (by
          change ‖‖v‖ • (s : EuclideanSpace ℝ (Fin q))‖ ≤ 1 / 2
          rw [hx]; exact hv.le), mem_univ _⟩
      · refine ((glueInl_eq_glueInr hM.toIsPartialMatching).2 ⟨s, ?_, ?_⟩).symm
        · change ‖v‖ • (s : EuclideanSpace ℝ (Fin q)) =
            ‖‖v‖ • (s : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q))
          rw [hx]
        · change (a : V) = T.toFun (s, ‖‖v‖ • (s : EuclideanSpace ℝ (Fin q))‖ • (‖v‖⁻¹ • v))
          rw [hx, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
          exact hav.symm
    · set c : openUnitBall q × HandleSphere (m + 1) := ofRecharted _ _ b with hc
      by_cases hb : ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ ≤ 1 / 2
      · exact Or.inr ⟨b, ⟨mem_closedBall_zero_iff.2 hb, mem_univ _⟩, rfl⟩
      rw [not_le] at hb
      have hx0 : (c.1 : EuclideanSpace ℝ (Fin q)) ≠ 0 :=
        norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
      cases isEmpty_or_nonempty (HandleSphere q) with
      | inl hq =>
        refine (hx0 ?_).elim
        by_contra hne
        exact hq.false ⟨‖(c.1 : EuclideanSpace ℝ (Fin q))‖⁻¹ • c.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]⟩
      | inr hq =>
        obtain ⟨s₀⟩ := hq
        set s := normalizeTo s₀ (c.1 : EuclideanSpace ℝ (Fin q)) with hs
        set v : EuclideanSpace ℝ (Fin (m + 1)) := ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ •
          (c.2 : EuclideanSpace ℝ (Fin (m + 1))) with hv
        have hvn : ‖v‖ = ‖(c.1 : EuclideanSpace ℝ (Fin q))‖ := by
          rw [hv, norm_smul, norm_coe_handleSphere, mul_one, norm_norm]
        have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hvn]; linarith : (0 : ℝ) < ‖v‖).ne'
        have hmem : T.toFun (s, v) ∈ T.complement := fun hcore => hv0 ((tube_mem_core T).1 hcore)
        refine Or.inl ⟨⟨_, hmem⟩, ?_, ?_⟩
        · rintro ⟨⟨s', v'⟩, ⟨_, hv'⟩, e'⟩
          have := congrArg Prod.snd (tube_injective T e')
          dsimp only at this
          rw [this, mem_ball_zero_iff, hvn] at hv'
          linarith
        · exact (glueInl_eq_glueInr hM.toIsPartialMatching).2
            ⟨s, (norm_smul_normalizeTo s₀ _).symm, rfl⟩
  let W : CompactManifold.{u} (manifoldModel (k + 1)) :=
    { carrier := Glued hM.toIsPartialMatching }
  have hnew : IsLocalDiffeomorph ((𝓡 q).prod (𝓡 m)) (manifoldModel (k + 1)) ∞
      (fun b : openUnitBall q × HandleSphere (m + 1) =>
        glueInr hM.toIsPartialMatching (toRecharted (newEmbedding h) _ b)) := fun b =>
    IsLocalDiffeomorphAt.comp
      (hf := (rechartedDiffeomorph (newEmbedding h)
        (openUnitBall q × HandleSphere (m + 1))).isLocalDiffeomorph b) (hg := hr _)
  refine ⟨W, ⟨{
    old := glueInl hM.toIsPartialMatching
    new := fun b => glueInr hM.toIsPartialMatching (toRecharted (newEmbedding h) _ b)
    old_isSmoothOpenEmbedding := ⟨isOpenEmbedding_glueInl _ ho, hl⟩
    new_isSmoothOpenEmbedding := ⟨isOpenEmbedding_glueInr _ ho, hnew⟩
    covers := range_glueInl_union_range_glueInr _
    old_eq_new := fun a x y => ?_ }⟩⟩
  refine (glueInl_eq_glueInr hM.toIsPartialMatching).trans ⟨fun hab => ?_, fun hab => hab.2⟩
  exact ⟨norm_ne_zero_iff.1 (hab.norm_ne_zero h), hab⟩

end Tube

end Novikov.WallSurgery.Normal
