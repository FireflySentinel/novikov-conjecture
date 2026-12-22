module

public import Novikov.WallSurgery.Tori.Normal.DegreeFundamental

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold

section Degree

variable {K n : ℕ} {γ : Twist 0 K} {y : StructureRep 0 n} (e : TwistedEmbedding K γ y)

def discZero : Disc 0 := ⟨0, mem_closedBall_self zero_le_one⟩

@[implicit_reducible]
def uniqueDiscZero : Unique (Disc 0) :=
  ⟨⟨discZero⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

def collapseFamily : C(Torus n × FibreSphere K, FibreSphere K) :=
  e.collapseAux.comp ⟨fun z => (z.1, (discZero, z.2)),
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩

def collapseAt (t : Torus n) : C(FibreSphere K, FibreSphere K) :=
  (collapseFamily e).comp ⟨fun w => (t, w), continuous_const.prodMk continuous_id⟩

theorem mapsTo_collapseAt (t : Torus n) :
    MapsTo (collapseAt e t) {OnePoint.infty} {OnePoint.infty} := fun x hx => by
  rw [mem_singleton_iff.1 hx]
  rfl

def torusPart : C(y.manifold × Fibre K, Torus n × Fibre K) :=
  ⟨fun q => ((e.toFun q).1.2, (e.toFun q).2),
    ((continuous_fst.comp e.isOpenEmbedding.continuous).snd).prodMk
      (continuous_snd.comp e.isOpenEmbedding.continuous)⟩

theorem isOpenEmbedding_torusPart : IsOpenEmbedding (torusPart e) := by
  let := uniqueDiscZero
  exact ((Homeomorph.uniqueProd (Disc 0) (Torus n)).prodCongr
    (Homeomorph.refl (Fibre K))).isOpenEmbedding.comp e.isOpenEmbedding

def smashTorus : C(Torus n × FibreSphere K, OnePoint (Torus n × Fibre K)) :=
  properLift (ContinuousMap.id (Torus n × Fibre K)) fun _ hL => hL

def scaledPart : C(I × OnePoint (y.manifold × Fibre K), OnePoint (Torus n × Fibre K)) :=
  properLift ⟨fun z => ((torusPart e (z.2.1, (z.1 : ℝ) • z.2.2)).1, z.2.2),
    (continuous_fst.comp ((torusPart e).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp continuous_snd))))).prodMk
      (continuous_snd.comp continuous_snd)⟩ fun L hL => by
    refine (isCompact_univ.prod (isCompact_univ.prod (hL.image continuous_snd))).of_isClosed_subset
      (hL.isClosed.preimage (ContinuousMap.continuous _)) fun z hz => ?_
    exact ⟨mem_univ _, mem_univ _, _, hz, rfl⟩

def embeddedPoint : C(y.manifold × Fibre K, OnePoint (Torus n × Fibre K)) :=
  (coeTorus n K).comp (torusPart e)

theorem isOpenEmbedding_embeddedPoint : IsOpenEmbedding (embeddedPoint e) :=
  OnePoint.isOpenEmbedding_coe.comp (isOpenEmbedding_torusPart e)

def thomCollapse : C(OnePoint (Torus n × Fibre K), OnePoint (y.manifold × Fibre K)) :=
  openCollapse (embeddedPoint e) (isOpenEmbedding_embeddedPoint e)

def thomMap (s : I) : C(OnePoint (Torus n × Fibre K), OnePoint (Torus n × Fibre K)) :=
  ((scaledPart e).comp ⟨fun z => (s, z), continuous_const.prodMk continuous_id⟩).comp
    (thomCollapse e)

theorem thomCollapse_infty : thomCollapse e OnePoint.infty = OnePoint.infty :=
  openCollapse_of_notMem _ _ _ fun ⟨_, hq⟩ => OnePoint.coe_ne_infty _ hq

theorem thomMap_smash (s : Torus n) (w : FibreSphere K) :
    thomMap e 1 (smashTorus (s, w)) = smashTorus (s, collapseFamily e (s, w)) := by
  induction w using OnePoint.rec with
  | infty =>
    change scaledPart e (1, thomCollapse e OnePoint.infty) = OnePoint.infty
    rw [thomCollapse_infty]
    rfl
  | coe w =>
    change scaledPart e (1, thomCollapse e ((s, w) : Torus n × Fibre K)) =
      smashTorus (s, e.collapseFun ((discZero, s), (w : FibreSphere K)))
    by_cases h : (s, w) ∈ range (torusPart e)
    · obtain ⟨⟨m, v⟩, hq⟩ := h
      have h₁ : thomCollapse e ((s, w) : Torus n × Fibre K) =
          ((m, v) : OnePoint (y.manifold × Fibre K)) := by
        rw [← hq]
        exact openCollapse_apply (embeddedPoint e) (isOpenEmbedding_embeddedPoint e) (m, v)
      have h₂ : e.toFun (m, v) = ((discZero, s), w) :=
        Prod.ext (Prod.ext (Subsingleton.elim _ _) (congrArg Prod.fst hq))
          (congrArg Prod.snd hq :)
      have h₃ := e.collapseFun_apply (m, v)
      rw [h₂] at h₃
      rw [h₁, h₃]
      change (((torusPart e (m, (1 : ℝ) • v)).1, v) : OnePoint (Torus n × Fibre K)) =
        ((s, v) : Torus n × Fibre K)
      rw [one_smul, hq]
    · have h₁ : thomCollapse e ((s, w) : Torus n × Fibre K) = OnePoint.infty :=
        openCollapse_of_notMem _ _ _ fun ⟨q, hq⟩ => h ⟨q, OnePoint.coe_injective hq⟩
      have h₂ : ((discZero, s), w) ∉ range e.toFun := fun ⟨q, hq⟩ =>
        h ⟨q, Prod.ext (congrArg (fun z => z.1.2) hq) (congrArg Prod.snd hq :)⟩
      rw [h₁, e.collapseFun_of_notMem _ _ h₂]
      rfl

theorem surjective_thomMap :
    ∀ h : MapsTo (thomMap e 1) {OnePoint.infty} {OnePoint.infty},
      Surjective (relMap (thomMap e 1) h (K + n)) := by
  intro hg
  obtain ⟨g, hgy⟩ := y.isHomotopyEquiv
  let := uniqueDiscZero
  set π := Homeomorph.uniqueProd (Disc 0) (Torus n) with hπ
  set πm : C(Target 0 n, Torus n) := ⟨π, π.continuous⟩ with hπm
  set πi : C(Torus n, Target 0 n) := ⟨π.symm, π.symm.continuous⟩ with hπi
  set f₀ : C(y.manifold, Torus n) :=
    ⟨fun x => (torusPart e (x, 0)).1, continuous_fst.comp ((torusPart e).continuous.comp
      (continuous_id.prodMk continuous_const))⟩ with hf₀
  set h₀ : C(Torus n, y.manifold) := g.invFun.comp πi with hh₀
  have hf : f₀.Homotopic (πm.comp g.toFun) := by
    rw [hgy]
    exact (ContinuousMap.Homotopic.refl πm).comp e.homotopic.homotopic
  have hπ₁ : πm.comp πi = ContinuousMap.id _ := ContinuousMap.ext π.apply_symm_apply
  have hπ₂ : πi.comp πm = ContinuousMap.id _ := ContinuousMap.ext π.symm_apply_apply
  have h₁ : (f₀.comp h₀).Homotopic (ContinuousMap.id _) := by
    refine (hf.comp (ContinuousMap.Homotopic.refl h₀)).trans ?_
    have h := (ContinuousMap.Homotopic.refl πm).comp
      (g.right_inv.comp (ContinuousMap.Homotopic.refl πi))
    rwa [ContinuousMap.id_comp, hπ₁] at h
  have h₂ : (h₀.comp f₀).Homotopic (ContinuousMap.id _) := by
    refine ((ContinuousMap.Homotopic.refl h₀).comp hf).trans ?_
    have e₁ : h₀.comp (πm.comp g.toFun) = g.invFun.comp g.toFun :=
      ContinuousMap.ext fun x => congrArg g.invFun (π.symm_apply_apply _)
    rw [e₁]
    exact g.left_inv
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  let L : C(OnePoint (Torus n × Fibre K), OnePoint (y.manifold × Fibre K)) :=
    (fibreLift (A := I) (h₀.comp ContinuousMap.snd)).comp
      ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩
  let J : C(OnePoint (y.manifold × Fibre K), OnePoint (Torus n × Fibre K)) :=
    (scaledPart e).comp ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩
  have hL : MapsTo L {OnePoint.infty} {OnePoint.infty} := fun x hx => by
    rw [mem_singleton_iff.1 hx]
    rfl
  have hJ : MapsTo J {OnePoint.infty} {OnePoint.infty} := fun x hx => by
    rw [mem_singleton_iff.1 hx]
    rfl
  have hJq (m : y.manifold) (v : Fibre K) :
      J ((m, v) : OnePoint (y.manifold × Fibre K)) = ((f₀ m, v) : Torus n × Fibre K) := by
    change (((torusPart e (m, ((0 : I) : ℝ) • v)).1, v) : OnePoint (Torus n × Fibre K)) = _
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_smul]
    rfl
  have hJL (z : OnePoint (Torus n × Fibre K)) :
      J (L z) = fibreLift (F := Fibre K) H₁.toContinuousMap (0, z) := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine (hJq (h₀ z.1) z.2).trans ?_
      exact congrArg (fun a : Torus n => ((a, z.2) : OnePoint (Torus n × Fibre K)))
        (H₁.apply_zero z.1).symm
  have hLJ (z : OnePoint (y.manifold × Fibre K)) :
      L (J z) = fibreLift (F := Fibre K) H₂.toContinuousMap (0, z) := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine (congrArg L (hJq z.1 z.2)).trans ?_
      exact congrArg (fun a : y.manifold => ((a, z.2) : OnePoint (y.manifold × Fibre K)))
        (H₂.apply_zero z.1).symm
  have hJLh : relMap (J.comp L) (hJ.comp hL) (K + n) =
      relMap (ContinuousMap.id _) (mapsTo_id _) (K + n) := by
    refine LinearMap.ext fun b => relative_homologyMap_eq_of_homotopy
      { toContinuousMap := fibreLift (F := Fibre K) H₁.toContinuousMap
        map_zero_left := fun z => (hJL z).symm
        map_one_left := fun z => by
          induction z using OnePoint.rec with
          | infty => rfl
          | coe z =>
            exact congrArg (fun a : Torus n => ((a, z.2) : OnePoint (Torus n × Fibre K)))
              (H₁.apply_one z.1) } _ _ _ _ (fun t x hx => ?_) _ b
    rw [mem_singleton_iff.1 hx]
    rfl
  have hLJh : relMap (L.comp J) (hL.comp hJ) (K + n) =
      relMap (ContinuousMap.id _) (mapsTo_id _) (K + n) := by
    refine LinearMap.ext fun b => relative_homologyMap_eq_of_homotopy
      { toContinuousMap := fibreLift (F := Fibre K) H₂.toContinuousMap
        map_zero_left := fun z => (hLJ z).symm
        map_one_left := fun z => by
          induction z using OnePoint.rec with
          | infty => rfl
          | coe z =>
            exact congrArg (fun a : y.manifold => ((a, z.2) : OnePoint (y.manifold × Fibre K)))
              (H₂.apply_one z.1) } _ _ _ _ (fun t x hx => ?_) _ b
    rw [mem_singleton_iff.1 hx]
    rfl
  have hJbij : Bijective (relMap J hJ (K + n)) := by
    refine ⟨LeftInverse.injective (g := relMap L hL (K + n)) fun b => ?_,
      RightInverse.surjective (g := relMap L hL (K + n)) fun b => ?_⟩
    · rw [relMap_comp, hLJh]
      exact relMap_id _ _ _
    · rw [relMap_comp, hJLh]
      exact relMap_id _ _ _
  set q₁ : y.manifold × Fibre K := (h₀ 0, 0) with hq₁
  set p₁ := torusPart e q₁ with hp₁
  have hcoe : MapsTo (ContinuousMap.mk ((↑) : y.manifold × Fibre K →
      OnePoint (y.manifold × Fibre K)) OnePoint.continuous_coe) {q₁}ᶜ
      {(q₁ : OnePoint (y.manifold × Fibre K))}ᶜ :=
    fun z hz h => hz (OnePoint.coe_injective h)
  have hj : MapsTo (embeddedPoint e) {q₁}ᶜ {(p₁ : OnePoint (Torus n × Fibre K))}ᶜ :=
    fun z hz h => hz ((isOpenEmbedding_embeddedPoint e).injective h)
  have hC : MapsTo (thomCollapse e) {(p₁ : OnePoint (Torus n × Fibre K))}ᶜ
      {(q₁ : OnePoint (y.manifold × Fibre K))}ᶜ := by
    intro z hz (h : thomCollapse e z = q₁)
    by_cases hr : z ∈ range (embeddedPoint e)
    · obtain ⟨q, rfl⟩ := hr
      have h' := (openCollapse_apply (embeddedPoint e) (isOpenEmbedding_embeddedPoint e) q).symm.trans h
      exact hz (congrArg (embeddedPoint e) (OnePoint.coe_injective h'))
    · exact OnePoint.infty_ne_coe q₁ ((openCollapse_of_notMem _ _ _ hr).symm.trans h)
  have hCinf : MapsTo (thomCollapse e) {OnePoint.infty} {OnePoint.infty} := fun x hx => by
    rw [mem_singleton_iff.1 hx]
    exact thomCollapse_infty e
  have hjbij : Bijective (relMap (embeddedPoint e) hj (K + n)) := by
    refine bijective_relMap_of_isOpenEmbedding _ (isOpenEmbedding_embeddedPoint e)
      isOpen_compl_singleton ?_ (eq_univ_of_forall fun z => ?_) _ _
    · ext q
      exact not_congr (isOpenEmbedding_embeddedPoint e).injective.eq_iff
    · by_cases h : z = p₁
      · exact Or.inl ⟨q₁, h.symm⟩
      · exact Or.inr h
  have hcoebij : Bijective (relMap _ hcoe (K + n)) := by
    refine bijective_relMap_of_isOpenEmbedding _ OnePoint.isOpenEmbedding_coe
      isOpen_compl_singleton ?_ (eq_univ_of_forall fun z => ?_) _ _
    · ext q
      exact not_congr OnePoint.coe_injective.eq_iff
    · induction z using OnePoint.rec with
      | infty => exact Or.inr (OnePoint.infty_ne_coe q₁)
      | coe q => exact Or.inl ⟨q, rfl⟩
  have hCbij : Bijective (relMap (thomCollapse e) hC (K + n)) := by
    have h : relMap (thomCollapse e) hC (K + n) ∘ relMap (embeddedPoint e) hj (K + n) =
        relMap _ hcoe (K + n) := funext fun b => by
      rw [Function.comp_apply, relMap_comp]
      exact relMap_congr (ContinuousMap.ext fun q =>
        openCollapse_apply (embeddedPoint e) (isOpenEmbedding_embeddedPoint e) q) _ _ _ _
    exact (Bijective.of_comp_iff _ hjbij).1 (h ▸ hcoebij)
  have hq : MapsTo (ContinuousMap.id (OnePoint (y.manifold × Fibre K))) {OnePoint.infty}
      {(q₁ : OnePoint (y.manifold × Fibre K))}ᶜ := fun x hx h =>
    OnePoint.coe_ne_infty q₁ (h.symm.trans hx)
  have hnat (b) : relMap (ContinuousMap.id _) hq (K + n)
        (relMap (thomCollapse e) hCinf (K + n) b) =
      relMap (thomCollapse e) hC (K + n) (resAt n K p₁ (K + n) b) := by
    unfold resAt
    rw [relMap_comp, relMap_comp]
    exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
  have hres : Surjective (relMap (ContinuousMap.id _) hq (K + n)) := fun w => by
    obtain ⟨u, hu⟩ := hCbij.2 w
    obtain ⟨b, hb⟩ := (bijective_resAt n K p₁).2 u
    exact ⟨relMap (thomCollapse e) hCinf (K + n) b, by rw [hnat, hb, hu]⟩
  have hinj : Injective (relMap (ContinuousMap.id _) hq (K + n)) := by
    obtain ⟨ε, -⟩ := exists_generator n K p₁
    let α := ((LinearEquiv.ofBijective _ hJbij).trans
      (LinearEquiv.ofBijective _ (bijective_resAt n K p₁))).trans ε
    let β := (LinearEquiv.ofBijective _ hCbij).symm.trans ε
    set f : ℤ →ₗ[ℤ] ℤ := β.toLinearMap ∘ₗ relMap (ContinuousMap.id _) hq (K + n) ∘ₗ
      α.symm.toLinearMap with hfdef
    have hfs : Surjective f := β.surjective.comp (hres.comp α.symm.surjective)
    obtain ⟨x, hx⟩ := hfs 1
    have hval (a : ℤ) : f a = a * f 1 := by
      rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
    have h1 : f 1 ≠ 0 := fun h => by
      rw [hval, h, mul_zero] at hx
      exact zero_ne_one hx
    have hfi : Injective f := fun a b h => by
      rw [hval a, hval b] at h
      exact mul_right_cancel₀ h1 h
    intro a b h
    refine α.injective (hfi (congrArg β ?_))
    change relMap (ContinuousMap.id _) hq (K + n) (α.symm (α a)) =
      relMap (ContinuousMap.id _) hq (K + n) (α.symm (α b))
    rwa [α.symm_apply_apply, α.symm_apply_apply]
  have hCs : Surjective (relMap (thomCollapse e) hCinf (K + n)) := fun w => by
    obtain ⟨u, hu⟩ := hCbij.2 (relMap (ContinuousMap.id _) hq (K + n) w)
    obtain ⟨b, hb⟩ := (bijective_resAt n K p₁).2 u
    exact ⟨b, hinj (by rw [hnat, hb, hu])⟩
  have hJ1 : MapsTo ((scaledPart e).comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩)
      {OnePoint.infty} {OnePoint.infty} := fun x hx => by
    rw [mem_singleton_iff.1 hx]
    rfl
  have h01 (b) : relMap _ hJ1 (K + n) b = relMap J hJ (K + n) b :=
    (relative_homologyMap_eq_of_homotopy
      { toContinuousMap := scaledPart e
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl } _ _ hJ hJ1 (fun t x hx => by
          rw [mem_singleton_iff.1 hx]
          rfl) _ b).symm
  intro w
  obtain ⟨u, hu⟩ := hJbij.2 w
  obtain ⟨b, hb⟩ := hCs u
  refine ⟨b, ?_⟩
  have h : relMap (thomMap e 1) hg (K + n) b =
      relMap _ hJ1 (K + n) (relMap (thomCollapse e) hCinf (K + n) b) := by
    rw [relMap_comp]
    exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
  rw [h, hb, h01, hu]

theorem isUnit_collapse_degree (t : Torus n) (d : ℤ)
    (hd : relMap (collapseAt e t) (mapsTo_collapseAt e t) K (sphereClass K) =
      d • sphereClass K) : IsUnit d := by
  have hat : collapseAt e t OnePoint.infty = OnePoint.infty := rfl
  set p := nearChart n K t 0 with hp
  have hg : MapsTo (thomMap e 1) {OnePoint.infty} {OnePoint.infty} := fun x hx => by
    rw [mem_singleton_iff.1 hx]
    change thomMap e 1 (smashTorus (t, OnePoint.infty)) = OnePoint.infty
    rw [thomMap_smash]
    rfl
  have key (a) : resAt n K p (K + n) (relMap (thomMap e 1) hg (K + n) a) =
      d • resAt n K p (K + n) a := by
    set τ := towerClass K n with hτ
    set q : C(Tower K n, OnePoint (Torus n × Fibre K)) :=
      smashTorus.comp ((torusNear n t).prodMap (ContinuousMap.id _)) with hq
    set G : C(Tower K n, Tower K n) := ⟨fun x => (x.1, collapseFamily e (torusNear n t x.1, x.2)),
      continuous_fst.prodMk ((collapseFamily e).continuous.comp
        (((torusNear n t).continuous.comp continuous_fst).prodMk continuous_snd))⟩ with hG
    have hGm : MapsTo G (farSet K n) (farSet K n) := fun x hx =>
      hx.imp id fun h => by
        change collapseFamily e (torusNear n t x.1, x.2) = OnePoint.infty
        rw [h]
        rfl
    have hGτ : relMap G hGm (K + n) τ = d • τ := by
      rw [← relMap_fibreMap K hat (mapsTo_collapseAt e t) d hd n]
      refine (relative_homologyMap_eq_of_homotopy
        { toFun := fun z => (z.2.1, collapseFamily e (torusNear n t ((z.1 : ℝ) • z.2.1), z.2.2))
          continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
            ((collapseFamily e).continuous.comp (((torusNear n t).continuous.comp
              ((continuous_subtype_val.comp continuous_fst).smul
                (continuous_fst.comp continuous_snd))).prodMk
                  (continuous_snd.comp continuous_snd)))
          map_zero_left := fun x => by
            change (x.1, collapseFamily e (torusNear n t (((0 : I) : ℝ) • x.1), x.2)) =
              (x.1, collapseFamily e (t, x.2))
            rw [show ((0 : I) : ℝ) = 0 from rfl, zero_smul, torusNear_zero]
          map_one_left := fun x => by
            change (x.1, collapseFamily e (torusNear n t (((1 : I) : ℝ) • x.1), x.2)) =
              (x.1, collapseFamily e (torusNear n t x.1, x.2))
            rw [show ((1 : I) : ℝ) = 1 from rfl, one_smul] } _ _
        (mapsTo_fibreMap K hat n) hGm (fun s x hx => ?_) _ τ).symm
      refine hx.imp id fun h => ?_
      change collapseFamily e (torusNear n t ((s : ℝ) • x.1), x.2) = OnePoint.infty
      rw [h]
      rfl
    have hgq : (thomMap e 1).comp q = q.comp G := ContinuousMap.ext fun x =>
      thomMap_smash e (torusNear n t x.1) x.2
    set B := (fun v : Fibre K => collapseAt e t v) ⁻¹'
      (((↑) : Fibre K → FibreSphere K) '' closedBall 0 1) with hB
    have hBc : IsCompact B := by
      have h₁ : IsClosed (collapseAt e t ⁻¹'
          (((↑) : Fibre K → FibreSphere K) '' closedBall 0 1)) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.preimage
          (collapseAt e t).continuous
      refine ((OnePoint.isClosed_iff_of_notMem ?_).1 h₁).2
      rintro ⟨v, -, hv⟩
      exact OnePoint.coe_ne_infty v hv
    obtain ⟨R₀, hR₀⟩ := hBc.isBounded.subset_closedBall 0
    set R := max R₀ 1 with hR
    let C (r : ℝ) : Set (Fin (K + n) → ℝ) :=
      splitHomeo K n ⁻¹' ({0} ×ˢ (toFibre K ⁻¹' closedBall 0 r))
    have hCmem (r : ℝ) (x) : x ∈ C r ↔ (splitHomeo K n x).1 = 0 ∧
        ‖toFibre K (splitHomeo K n x).2‖ ≤ r := by
      change (splitHomeo K n x).1 = 0 ∧ toFibre K (splitHomeo K n x).2 ∈ closedBall 0 r ↔ _
      rw [mem_closedBall_zero_iff]
    have hCc (r : ℝ) : IsCompact (C r) :=
      (splitHomeo K n).toHomeomorph.isCompact_preimage.2
        (isCompact_singleton.prod ((toFibre K).toHomeomorph.isCompact_preimage.2
          (isCompact_closedBall _ _)))
    have hCv (r : ℝ) : Convex ℝ (C r) :=
      ((convex_singleton (0 : Fin n → ℝ)).prod ((convex_closedBall (0 : Fibre K) r).linear_preimage
        (toFibre K).toLinearEquiv.toLinearMap)).linear_preimage
          (splitHomeo K n).toLinearEquiv.toLinearMap
    have hC0 (r : ℝ) (hr : 0 ≤ r) : (0 : Fin (K + n) → ℝ) ∈ C r := by
      rw [hCmem, map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero]
      exact ⟨rfl, hr⟩
    have hnp (x) (r : ℝ) (hx : x ∈ C r) :
        nearChart n K t x = (t, toFibre K (splitHomeo K n x).2) := by
      change (torusNear n t (splitHomeo K n x).1, _) = _
      rw [((hCmem r x).1 hx).1, torusNear_zero]
    let V (r : ℝ) : Set (OnePoint (Torus n × Fibre K)) := (nearPoint n K t '' C r)ᶜ
    have hVinf (r : ℝ) : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K)))
        {OnePoint.infty} (V r) := by
      rintro _ rfl ⟨x, -, hx⟩
      exact OnePoint.coe_ne_infty _ hx
    have hVp (r : ℝ) (hr : 0 ≤ r) : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K)))
        (V r) {(p : OnePoint (Torus n × Fibre K))}ᶜ :=
      fun z hz (h : z = p) => hz ⟨0, hC0 r hr, h.symm⟩
    have hqV (r : ℝ) : MapsTo q (farSet K n) (V r) := by
      rintro ⟨u, v⟩ hx ⟨x, hxC, h⟩
      induction v using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ h
      | coe v =>
        have h' : nearChart n K t x = (torusNear n t u, v) := OnePoint.coe_injective h
        rw [hnp x r hxC] at h'
        have hu : u = 0 := (isOpenEmbedding_torusNear n t).injective
          ((congrArg Prod.fst h').symm.trans (torusNear_zero n t).symm)
        rcases hx with hx | hx
        · exact hx hu
        · exact OnePoint.coe_ne_infty v hx
    have hqp : MapsTo q (originCompl K n) {(p : OnePoint (Torus n × Fibre K))}ᶜ := by
      rintro ⟨u, v⟩ hx (h : q (u, v) = p)
      induction v using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty p h.symm
      | coe v =>
        have h' : (torusNear n t u, v) = (t, (0 : Fibre K)) :=
          (OnePoint.coe_injective h).trans (nearChart_zero n K t)
        have hu : u = 0 := (isOpenEmbedding_torusNear n t).injective
          ((congrArg Prod.fst h').trans (torusNear_zero n t).symm)
        have hv : v = 0 := congrArg Prod.snd h'
        exact hx (by rw [hu, hv]; rfl)
    have hg1 : MapsTo (thomMap e 1) (V R) (V 1) := by
      rintro z hz ⟨x, hxC, hx⟩
      induction z using OnePoint.rec with
      | infty =>
        have h := hg (mem_singleton OnePoint.infty)
        rw [mem_singleton_iff] at h
        exact OnePoint.coe_ne_infty _ (hx.trans h)
      | coe z =>
        obtain ⟨s, w⟩ := z
        have h₁ : nearPoint n K t x = smashTorus (s, collapseFamily e (s, w)) :=
          hx.trans (thomMap_smash e s w)
        generalize hc : collapseFamily e (s, (w : FibreSphere K)) = c at h₁
        induction c using OnePoint.rec with
        | infty => exact OnePoint.coe_ne_infty _ h₁
        | coe v =>
          have h₂ : nearChart n K t x = (s, v) := OnePoint.coe_injective h₁
          rw [hnp x 1 hxC] at h₂
          obtain rfl : t = s := congrArg Prod.fst h₂
          have hv : ‖v‖ ≤ 1 := by
            have hs : toFibre K (splitHomeo K n x).2 = v := congrArg Prod.snd h₂
            rw [← hs]
            exact ((hCmem 1 x).1 hxC).2
          have hw : w ∈ B := ⟨v, mem_closedBall_zero_iff.2 hv, hc.symm⟩
          have hwR : ‖w‖ ≤ R := (mem_closedBall_zero_iff.1 (hR₀ hw)).trans (le_max_left _ _)
          set x' := (splitHomeo K n).symm (0, (toFibre K).symm w) with hx'
          have hx'C : x' ∈ C R := by
            rw [hCmem, hx', ContinuousLinearEquiv.apply_symm_apply,
              ContinuousLinearEquiv.apply_symm_apply]
            exact ⟨rfl, hwR⟩
          exact hz ⟨x', hx'C, congrArg (fun a : Torus n × Fibre K =>
            (a : OnePoint (Torus n × Fibre K))) (nearChart_split n K t w)⟩
    have h1R : (1 : ℝ) ≤ R := le_max_right _ _
    have hR1 : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) (V R) (V 1) := by
      refine fun z hz ⟨x, hxC, hx⟩ => hz ⟨x, ?_, hx⟩
      exact (hCmem R x).2 ⟨((hCmem 1 x).1 hxC).1, ((hCmem 1 x).1 hxC).2.trans h1R⟩
    have hR0 : 0 ≤ R := zero_le_one.trans h1R
    have hbij : Bijective (relMap (ContinuousMap.id _) (hVp R hR0) (K + n)) :=
      bijective_res_near n K t (C R) (hCc R) (hCv R) 0 (hC0 R hR0) (hVp R hR0) (K + n)
    have hnear : MapsTo (nearPoint n K t) {0}ᶜ {(p : OnePoint (Torus n × Fibre K))}ᶜ :=
      fun z hz h => hz ((isOpenEmbedding_nearPoint n K t).injective h)
    have hnbij : Bijective (relMap (nearPoint n K t) hnear (K + n)) := by
      refine bijective_relMap_of_isOpenEmbedding _ (isOpenEmbedding_nearPoint n K t)
        isOpen_compl_singleton ?_ (eq_univ_of_forall fun z => ?_) _ _
      · ext v
        exact not_congr (isOpenEmbedding_nearPoint n K t).injective.eq_iff
      · by_cases h : z = p
        · exact Or.inl ⟨0, h.symm⟩
        · exact Or.inr h
    obtain ⟨ε, hε, hmt⟩ := exists_modelTower K n
    have hgen : relMap (ContinuousMap.id _) (hVp R hR0) (K + n)
          (relMap q (hqV R) (K + n) τ) =
        ε • relMap (nearPoint n K t) hnear (K + n) (localStandardClass (K + n)) := by
      have h₁ : relMap (ContinuousMap.id _) (hVp R hR0) (K + n)
            (relMap q (hqV R) (K + n) τ) =
          relMap q hqp (K + n)
            (relMap (ContinuousMap.id (Tower K n)) (farSet_subset K n) (K + n) τ) := by
        rw [relMap_comp, relMap_comp]
        exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
      rw [h₁, hτ, relMap_towerClass, relMap_comp, hmt, map_zsmul]
      exact congrArg (ε • ·) (relMap_congr rfl _ _ _ _)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, relMap (ContinuousMap.id _) (hVinf R) (K + n) a =
        k • relMap q (hqV R) (K + n) τ := by
      obtain ⟨c, hc⟩ := hnbij.2 (resAt n K p (K + n) a)
      refine ⟨RealLocalHomology.Cycles.topEquiv (K + n) c * ε, hbij.1 ?_⟩
      have h₁ : relMap (ContinuousMap.id _) (hVp R hR0) (K + n)
            (relMap (ContinuousMap.id _) (hVinf R) (K + n) a) = resAt n K p (K + n) a :=
        relMap_id_id _ _ (mapsTo_infty_point n K p) _ _
      have h₂ : ε * ε = 1 := by
        rcases Int.isUnit_iff.1 hε with rfl | rfl <;> rfl
      rw [h₁, map_zsmul, hgen, smul_smul, mul_assoc, h₂, mul_one, ← map_zsmul,
        ← eq_smul_localStandardClass c, hc]
    have hga : relMap (ContinuousMap.id _) (hVinf 1) (K + n)
          (relMap (thomMap e 1) hg (K + n) a) =
        k • d • relMap q (hqV 1) (K + n) τ := by
      have h₁ : relMap (ContinuousMap.id _) (hVinf 1) (K + n)
            (relMap (thomMap e 1) hg (K + n) a) =
          relMap (thomMap e 1) hg1 (K + n)
            (relMap (ContinuousMap.id _) (hVinf R) (K + n) a) := by
        rw [relMap_comp, relMap_comp]
        exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
      have h₂ : relMap (thomMap e 1) hg1 (K + n) (relMap q (hqV R) (K + n) τ) =
          relMap q (hqV 1) (K + n) (relMap G hGm (K + n) τ) := by
        rw [relMap_comp, relMap_comp]
        exact relMap_congr hgq _ _ _ _
      rw [h₁, hk, map_zsmul, h₂, hGτ, map_zsmul]
    have ha1 : relMap (ContinuousMap.id _) (hVinf 1) (K + n) a =
        k • relMap q (hqV 1) (K + n) τ := by
      have h₁ : relMap (ContinuousMap.id _) (hVinf 1) (K + n) a =
          relMap (ContinuousMap.id _) hR1 (K + n)
            (relMap (ContinuousMap.id _) (hVinf R) (K + n) a) :=
        (relMap_id_id (hVinf R) hR1 (hVinf 1) _ _).symm
      have h₂ : relMap (ContinuousMap.id _) hR1 (K + n) (relMap q (hqV R) (K + n) τ) =
          relMap q (hqV 1) (K + n) τ :=
        relMap_comp q (hqV R) (ContinuousMap.id _) hR1 (K + n) τ
      rw [h₁, hk, map_zsmul, h₂]
    have hfin (b) : resAt n K p (K + n) b =
        relMap (ContinuousMap.id _) (hVp 1 zero_le_one) (K + n)
          (relMap (ContinuousMap.id _) (hVinf 1) (K + n) b) :=
      (relMap_id_id (hVinf 1) (hVp 1 zero_le_one) (mapsTo_infty_point n K p) _ _).symm
    rw [hfin, hfin a, hga, ha1, map_zsmul, map_zsmul, map_zsmul, smul_comm]
  obtain ⟨ε, z, hz⟩ := exists_generator n K p
  obtain ⟨a, ha⟩ := surjective_thomMap e hg z
  rw [← ha, key, map_zsmul, smul_eq_mul] at hz
  exact IsUnit.of_mul_eq_one _ hz

end Degree

def sphereMap {K : ℕ} (γ : Twist 0 K) (r : Fibre K ≃L[ℝ] Fibre K) : TwistedSphereMap γ :=
  ⟨⟨fun p => Homeomorph.onePointCongr r.symm.toHomeomorph p.2,
      (Homeomorph.onePointCongr r.symm.toHomeomorph).continuous.comp continuous_snd⟩,
    fun _ => rfl, fun u => isEmptyElim u⟩

theorem exists_joined_sphereMap_collapse {K n : ℕ} {γ : Twist 0 K} {y : StructureRep 0 n}
    (hK : 2 ≤ K) (e : TwistedEmbedding K γ y) (t : Torus n) :
    ∃ r : Fibre K ≃L[ℝ] Fibre K, Joined (sphereMap γ r) (e.collapse t) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  obtain ⟨d, hd⟩ := exists_zsmul_sphereClass (m + 1)
    (relMap (collapseAt e t) (mapsTo_collapseAt e t) (m + 1) (sphereClass (m + 1)))
  obtain ⟨r, hr⟩ := exists_linearSphere_degree (m := m) d (isUnit_collapse_degree e t d hd)
  obtain ⟨H⟩ := homotopicRel_of_degree hK (linearSphere r.symm) (collapseAt e t)
    (mapsTo_linearSphere r.symm) (mapsTo_collapseAt e t) d hr hd
  let F : C(unitInterval, C(Disc 0 × FibreSphere (m + 1), FibreSphere (m + 1))) :=
    ContinuousMap.curry ⟨fun z => H (z.1, z.2.2),
      H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩
  have h₁ (s : unitInterval) (d : Disc 0) : F s (d, OnePoint.infty) = OnePoint.infty :=
    H.eq_fst s (mem_singleton _)
  refine ⟨r, ⟨⟨⟨fun s => ⟨F s, h₁ s, fun u => isEmptyElim u⟩,
    F.continuous.subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · exact Subtype.ext (ContinuousMap.ext fun z => H.apply_zero z.2)
  · refine Subtype.ext (ContinuousMap.ext fun z => (H.apply_one z.2).trans ?_)
    obtain ⟨x, w⟩ := z
    obtain rfl : x = discZero := Subsingleton.elim _ _
    rfl

end Novikov.WallSurgery.Tori
