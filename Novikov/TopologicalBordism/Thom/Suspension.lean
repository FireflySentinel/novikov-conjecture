module

public import Novikov.TopologicalBordism.Thom.Stabilize
public import Novikov.TopologicalBordism.ThomSpace
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section

open Set Topology Function CategoryTheory Opposite
open scoped unitInterval Topology

namespace Novikov

open MicrobundleThomSpace

def TopologicalMicrobundle.prodSpace {B E H : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace H] [Zero H] (ξ : TopologicalMicrobundle B E H) (X : Type*)
    [TopologicalSpace X] : TopologicalMicrobundle (B × X) (E × X) H where
  sectionMap := ⟨fun p => (ξ.sectionMap p.1, p.2),
    (ξ.sectionMap.continuous.comp continuous_fst).prodMk continuous_snd⟩
  projection := ⟨fun p => (ξ.projection p.1, p.2),
    (ξ.projection.continuous.comp continuous_fst).prodMk continuous_snd⟩
  projection_section p := Prod.ext (ξ.projection_section p.1) rfl
  localCoordinates p := by
    obtain ⟨e, hx, hp, hs⟩ := ξ.localCoordinates p.1
    let a : (B × H) × X ≃ₜ (B × X) × H :=
      (Homeomorph.prodAssoc B H X).trans (((Homeomorph.refl B).prodCongr (Homeomorph.prodComm H X)).trans
        (Homeomorph.prodAssoc B X H).symm)
    refine ⟨(e.prod (OpenPartialHomeomorph.refl X)).transHomeomorph a, ⟨hx, mem_univ _⟩,
      fun z hz => ?_, fun y hy => ?_⟩
    · exact Prod.ext (hp _ hz.1) rfl
    · change (((e (ξ.sectionMap y.1)).1, y.2), (e (ξ.sectionMap y.1)).2) = (y, 0)
      rw [hs y.1 hy.1]

section Suspension

variable {B B' E E' X : Type} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace X] {k : ℕ}

def suspensionParameter (s : I) : ℝ := (2 * (s : ℝ) - 1) / ((s : ℝ) * (1 - s))

variable (ξ : TopologicalMicrobundle B E (Fin k → ℝ))
  (η : TopologicalMicrobundle B' E' (Fin (k + 1) → ℝ))

structure MicrobundleSuspensionMap where
  base : C(B, B')
  total : C(E × ℝ, E')
  isEmbedding : IsEmbedding fun p : E × ℝ => (total p, ξ.projection p.1)
  range_eq : range (fun p : E × ℝ => (total p, ξ.projection p.1)) =
    {w | η.projection w.1 = base w.2}

variable {ξ η} (T : MicrobundleSuspensionMap ξ η)

theorem MicrobundleSuspensionMap.projection_total (p : E × ℝ) :
    η.projection (T.total p) = T.base (ξ.projection p.1) := by
  have h : (T.total p, ξ.projection p.1) ∈ {w | η.projection w.1 = T.base w.2} :=
    T.range_eq ▸ mem_range_self p
  exact h

open Classical in
def MicrobundleSuspensionMap.thomMap (X : Type) [TopologicalSpace X]
    (p : MicrobundleThomSpace (ξ.prodSpace X) × I) : MicrobundleThomSpace (η.prodSpace X) :=
  if 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 then
    Option.map (fun q : E × X => (T.total (q.1, suspensionParameter p.2), q.2)) p.1
  else infinity (η.prodSpace X)

end Suspension

section Twisted

variable {S S' : SSet.{0}} {k : ℕ} (φ : S ⟶ S') (τ : SimplicialTwist S k)
  (τ' : SimplicialTwist S' (k + 1))

structure SimplicialTwist.IsSuspension : Prop where
  transition : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : S.obj (op n)) (t : Delta m)
    (v : RealFiber k) (s : ℝ), τ'.transition α (φ.app (op n) x) t (Fin.snoc v s) =
      Fin.snoc (τ.transition α x t v) s

variable (c : τ'.Chart)

open Classical in
def suspensionInverseRaw (r : RealizationRaw S) (w : RealFiber (k + 1)) : τ.Total × ℝ :=
  if c.W r.1 (φ.app (op r.1) r.2.1) r.2.2 then
    (τ.point r.1 r.2.1 r.2.2 (Fin.init (α := fun _ => ℝ)
        ((c.F r.1 (φ.app (op r.1) r.2.1) r.2.2).symm w)),
      (c.F r.1 (φ.app (op r.1) r.2.1) r.2.2).symm w (Fin.last k))
  else (τ.zeroSection (Quot.mk _ r), 0)

variable {φ τ τ'}

theorem suspensionInverseRaw_step (h : τ.IsSuspension φ τ') {m n : SimplexCategory} (α : m ⟶ n)
    (x : S.obj (op n)) (t : Delta m) (w : RealFiber (k + 1)) :
    suspensionInverseRaw φ τ τ' c (realizationRawMk S m (S.map α.op x) t) w =
      suspensionInverseRaw φ τ τ' c (realizationRawMk S n x (deltaMap α t)) w := by
  classical
  have hx : φ.app (op m) (S.map α.op x) = S'.map α.op (φ.app (op n) x) :=
    ConcreteCategory.congr_hom (φ.naturality α.op) x
  have hW : c.W m (φ.app (op m) (S.map α.op x)) t ↔ c.W n (φ.app (op n) x) (deltaMap α t) :=
    (iff_of_eq (congrArg (fun y => c.W m y t) hx)).trans (c.W_step α (φ.app (op n) x) t)
  change (if c.W m (φ.app (op m) (S.map α.op x)) t then
      (τ.point m (S.map α.op x) t (Fin.init (α := fun _ => ℝ)
          ((c.F m (φ.app (op m) (S.map α.op x)) t).symm w)),
        (c.F m (φ.app (op m) (S.map α.op x)) t).symm w (Fin.last k))
      else (τ.zeroSection (realizationModelMk S m (S.map α.op x) t), 0)) =
    if c.W n (φ.app (op n) x) (deltaMap α t) then
      (τ.point n x (deltaMap α t) (Fin.init (α := fun _ => ℝ)
          ((c.F n (φ.app (op n) x) (deltaMap α t)).symm w)),
        (c.F n (φ.app (op n) x) (deltaMap α t)).symm w (Fin.last k))
      else (τ.zeroSection (realizationModelMk S n x (deltaMap α t)), 0)
  by_cases hw : c.W n (φ.app (op n) x) (deltaMap α t)
  · rw [ite_eq_left (hW.mpr hw), ite_eq_left hw]
    have e : (c.F m (φ.app (op m) (S.map α.op x)) t).symm w =
        τ'.transition α (φ.app (op n) x) t
          ((c.F n (φ.app (op n) x) (deltaMap α t)).symm w) := by
      refine (congrArg (fun y => (c.F m y t).symm w) hx).trans ?_
      refine (c.F _ _ t).symm_apply_eq.mpr ?_
      rw [c.F_step α (φ.app (op n) x) t _ hw, Homeomorph.apply_symm_apply]
    generalize (c.F n (φ.app (op n) x) (deltaMap α t)).symm w = u at e ⊢
    have et : τ'.transition α (φ.app (op n) x) t u =
        Fin.snoc (α := fun _ => ℝ) (τ.transition α x t (Fin.init (α := fun _ => ℝ) u))
          (u (Fin.last k)) :=
      (congrArg (τ'.transition α (φ.app (op n) x) t)
        (Fin.snoc_init_self (α := fun _ => ℝ) u).symm).trans (h.transition α x t _ _)
    rw [e, et, Fin.init_snoc, Fin.snoc_last]
    exact Prod.ext (τ.point_step α x t _) rfl
  · rw [ite_eq_right fun h => hw (hW.mp h), ite_eq_right hw]
    exact Prod.ext (congrArg τ.zeroSection (SimplicialTwist.base_step α x t)) rfl

def suspensionInverse (h : τ.IsSuspension φ τ') (b : RealizationModel S) (w : RealFiber (k + 1)) :
    τ.Total × ℝ :=
  Quot.lift (fun r => suspensionInverseRaw φ τ τ' c r w) (fun a a' ha => by
    cases ha with
    | step α x t => exact suspensionInverseRaw_step c h α x t w) b

theorem continuous_suspensionInverse (h : τ.IsSuspension φ τ') :
    Continuous fun z : (realizationModelMap φ ⁻¹' c.baseSet) × RealFiber (k + 1) =>
      suspensionInverse c h z.1.1 z.2 := by
  let U : Set (RealizationModel S) := realizationModelMap φ ⁻¹' c.baseSet
  have hU : IsOpen U := c.isOpen_baseSet.preimage (realizationModelMap_continuous φ)
  have hq : IsQuotientMap (U.restrictPreimage (Quot.mk (RealizationRelation S))) :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen hU
  refine hq.continuous_lift_prod_left ?_
  let V : Set (RealizationRaw S × RealFiber (k + 1)) :=
    {z | c.W z.1.1 (φ.app (op z.1.1) z.1.2.1) z.1.2.2}
  have hV : ContinuousOn (fun z : RealizationRaw S × RealFiber (k + 1) =>
      suspensionInverseRaw φ τ τ' c z.1 z.2) V := by
    rintro ⟨⟨n, x, t⟩, w⟩ hz
    refine ContinuousAt.continuousWithinAt ?_
    let y := φ.app (op n) x
    have hs₁ : IsOpenEmbedding (@Sigma.mk (S.obj (op n)) (fun _ => Delta n) x) :=
      IsOpenEmbedding.sigmaMk
    have hs₂ : IsOpenEmbedding (@Sigma.mk SimplexCategory
        (fun m => Σ _ : S.obj (op m), Delta m) n) :=
      IsOpenEmbedding.sigmaMk
    have hs : IsOpenEmbedding (Prod.map (fun t : Delta n => realizationRawMk S n x t)
        (id : RealFiber (k + 1) → RealFiber (k + 1))) :=
      (hs₂.comp hs₁).prodMap IsOpenEmbedding.id
    have ho : IsOpen {z : Delta n × RealFiber (k + 1) | c.W n y z.1} :=
      (c.isOpen_W n y).preimage continuous_fst
    have h₁ : ContinuousOn (fun z : Delta n × RealFiber (k + 1) =>
        (c.F n y z.1).symm z.2) {z | c.W n y z.1} := c.continuousOn_F_symm n y
    have hinit : Continuous fun u : RealFiber (k + 1) => Fin.init (α := fun _ => ℝ) u :=
      continuous_pi fun i => continuous_apply i.castSucc
    have h₂ : ContinuousOn (fun z : Delta n × RealFiber (k + 1) =>
        (τ.point n x z.1 (Fin.init (α := fun _ => ℝ) ((c.F n y z.1).symm z.2)),
          (c.F n y z.1).symm z.2 (Fin.last k))) {z | c.W n y z.1} :=
      ((τ.continuous_point n x).comp_continuousOn
        (continuous_fst.continuousOn.prodMk (hinit.comp_continuousOn h₁))).prodMk
        ((continuous_apply (Fin.last k)).comp_continuousOn h₁)
    have h₃ : ContinuousOn (fun z : Delta n × RealFiber (k + 1) =>
        suspensionInverseRaw φ τ τ' c (realizationRawMk S n x z.1) z.2) {z | c.W n y z.1} :=
      h₂.congr fun z hz => by
        classical
        exact ite_eq_left hz
    exact (hs.continuousAt_iff (g := fun z : RealizationRaw S × RealFiber (k + 1) =>
      suspensionInverseRaw φ τ τ' c z.1 z.2) (x := (t, w))).mp
      (h₃.continuousAt (ho.mem_nhds hz))
  exact hV.comp_continuous
    (f := fun z : (Quot.mk (RealizationRelation S) ⁻¹' U) × RealFiber (k + 1) =>
      ((z.1 : RealizationRaw S), z.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun z => z.1.property

theorem suspensionInverse_spec (h : τ.IsSuspension φ τ') (n : SimplexCategory) (x : S.obj (op n))
    (t : Delta n) (w : RealFiber (k + 1)) (hw : c.W n (φ.app (op n) x) t) :
    suspensionInverse c h (realizationModelMk S n x t) w =
      (τ.point n x t (Fin.init (α := fun _ => ℝ) ((c.F n (φ.app (op n) x) t).symm w)),
        (c.F n (φ.app (op n) x) t).symm w (Fin.last k)) := by
  classical
  exact ite_eq_left hw

variable (T : C(τ.Total × ℝ, τ'.Total))
  (hT : ∀ n (x : S.obj (op n)) (t : Delta n) (v : RealFiber k) (s : ℝ),
    T (τ.point n x t v, s) = τ'.point n (φ.app (op n) x) t (Fin.snoc v s))

include hT in
theorem projection_suspension (p : τ.Total × ℝ) :
    τ'.projection (T p) = realizationModelMap φ (τ.projection p.1) := by
  obtain ⟨z, s⟩ := p
  obtain ⟨⟨n, x, t, v⟩, rfl⟩ := Quot.mk_surjective z
  exact congrArg τ'.projection (hT n x t v s)

include hT in
theorem suspensionInverse_total (h : τ.IsSuspension φ τ') (p : τ.Total × ℝ)
    (hp : realizationModelMap φ (τ.projection p.1) ∈ c.baseSet) :
    T p ∈ c.totalSet ∧ suspensionInverse c h (τ.projection p.1) (c.coord (T p)).2 = p := by
  obtain ⟨z, s⟩ := p
  obtain ⟨⟨n, x, t, v⟩, rfl⟩ := Quot.mk_surjective z
  have hw : c.W n (φ.app (op n) x) t := hp
  have e : T (Quot.mk _ ⟨n, x, (t, v)⟩, s) = τ'.point n (φ.app (op n) x) t (Fin.snoc v s) :=
    hT n x t v s
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hw
  · rw [e, c.coord_point n _ t _ hw]
    change suspensionInverse c h (realizationModelMk S n x t) _ = _
    rw [suspensionInverse_spec c h n x t _ hw, Homeomorph.symm_apply_apply, Fin.init_snoc,
      Fin.snoc_last]
    rfl

include hT in
theorem suspension_suspensionInverse (h : τ.IsSuspension φ τ') (b : RealizationModel S)
    (w : RealFiber (k + 1)) (hb : realizationModelMap φ b ∈ c.baseSet) :
    T (suspensionInverse c h b w) = c.inverse (realizationModelMap φ b) w ∧
      τ.projection (suspensionInverse c h b w).1 = b := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective b
  have hw : c.W n (φ.app (op n) x) t := hb
  change T (suspensionInverse c h (realizationModelMk S n x t) w) =
      c.inverse (realizationModelMk S' n (φ.app (op n) x) t) w ∧
    τ.projection (suspensionInverse c h (realizationModelMk S n x t) w).1 =
      realizationModelMk S n x t
  rw [suspensionInverse_spec c h n x t w hw, c.inverse_mk n _ t w hw]
  refine ⟨(hT n x t _ _).trans (congrArg (τ'.point n (φ.app (op n) x) t) ?_), rfl⟩
  exact Fin.snoc_init_self (α := fun _ => ℝ) _

include hT in
theorem isEmbedding_suspension (h : τ.IsSuspension φ τ')
    (hcharts : ∀ b : RealizationModel S', ∃ c : τ'.Chart, b ∈ c.baseSet) :
    IsEmbedding fun p : τ.Total × ℝ => (T p, τ.projection p.1) := by
  let Ψ := fun p : τ.Total × ℝ => (T p, τ.projection p.1)
  have hΨ : Continuous Ψ := T.continuous.prodMk (τ.projection.continuous.comp continuous_fst)
  have key (p : τ.Total × ℝ) : ∃ O : Set (τ'.Total × RealizationModel S), IsOpen O ∧ Ψ p ∈ O ∧
      ∃ R : τ'.Total × RealizationModel S → τ.Total × ℝ, ContinuousOn R O ∧
        ∀ q, Ψ q ∈ O → R (Ψ q) = q := by
    obtain ⟨c, hc⟩ := hcharts (realizationModelMap φ (τ.projection p.1))
    let O : Set (τ'.Total × RealizationModel S) :=
      c.totalSet ×ˢ (realizationModelMap φ ⁻¹' c.baseSet)
    have hO : IsOpen O := c.isOpen_totalSet.prod
      (c.isOpen_baseSet.preimage (realizationModelMap_continuous φ))
    refine ⟨O, hO, ⟨(suspensionInverse_total c T hT h p hc).1, hc⟩,
      fun w => suspensionInverse c h w.2 (c.coord w.1).2, ?_,
      fun q hq => (suspensionInverse_total c T hT h q hq.2).2⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous fun w : O => (c.coord w.1.1).2 :=
      continuous_snd.comp (c.continuousOn_coord.comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun w => w.2.1)
    exact (continuous_suspensionInverse c h).comp
      (f := fun w : O => ((⟨w.1.2, w.2.2⟩ : realizationModelMap φ ⁻¹' c.baseSet),
        (c.coord w.1.1).2))
      (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk h₁)
  refine ⟨isInducing_iff_nhds.mpr fun p => le_antisymm (hΨ.tendsto p).le_comap ?_, fun p q hpq => ?_⟩
  · intro W hW
    obtain ⟨W', hW'W, hW', hpW⟩ := mem_nhds_iff.mp hW
    obtain ⟨O, hO, hpO, R, hR, hRΨ⟩ := key p
    refine Filter.mem_comap.mpr ⟨O ∩ R ⁻¹' W', (hR.isOpen_inter_preimage hO hW').mem_nhds
      ⟨hpO, ?_⟩, fun q hq => hW'W ?_⟩
    · change R (Ψ p) ∈ W'
      rwa [hRΨ p hpO]
    · have h' : R (Ψ q) ∈ W' := hq.2
      rwa [hRΨ q hq.1] at h'
  · obtain ⟨O, -, hpO, R, -, hRΨ⟩ := key p
    change Ψ p = Ψ q at hpq
    rw [← hRΨ p hpO, hpq, hRΨ q (hpq ▸ hpO)]

include hT in
theorem range_suspension (h : τ.IsSuspension φ τ')
    (hcharts : ∀ b : RealizationModel S', ∃ c : τ'.Chart, b ∈ c.baseSet) :
    range (fun p : τ.Total × ℝ => (T p, τ.projection p.1)) =
      {w | τ'.projection w.1 = realizationModelMap φ w.2} := by
  ext ⟨e', b⟩
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
    change τ'.projection e' = realizationModelMap φ b
    rw [← h₁, ← h₂]
    exact projection_suspension T hT p
  · intro hb
    change τ'.projection e' = realizationModelMap φ b at hb
    obtain ⟨c, hc⟩ := hcharts (realizationModelMap φ b)
    have he : e' ∈ c.totalSet := by
      change τ'.projection e' ∈ c.baseSet
      rwa [hb]
    obtain ⟨h₁, h₂⟩ := suspension_suspensionInverse c T hT h b (c.coord e').2 hc
    refine ⟨suspensionInverse c h b (c.coord e').2, Prod.ext (h₁.trans ?_) h₂⟩
    rw [← hb, ← c.coord_fst e']
    exact c.inverse_coord e' he

end Twisted

theorem isSuspension_oriented (k : ℕ) :
    (orientedUniversalTwist k).IsSuspension (orientedClassifyingStabilize k)
      (orientedUniversalTwist (k + 1)) :=
  ⟨fun α x t v s => orientedTransition_stabilize k α x t v s⟩

def orientedSuspensionMap (k : ℕ) :
    MicrobundleSuspensionMap (orientedUniversalTwist k).universalMicrobundle
      (orientedUniversalTwist (k + 1)).universalMicrobundle where
  base := orientedBaseStabilize k
  total := orientedTotalStabilize k
  isEmbedding := isEmbedding_suspension (orientedTotalStabilize k) (fun _ _ _ _ _ => rfl)
    (isSuspension_oriented k) (orientedUniversalTwist (k + 1)).exists_chart
  range_eq := range_suspension (orientedTotalStabilize k) (fun _ _ _ _ _ => rfl)
    (isSuspension_oriented k) (orientedUniversalTwist (k + 1)).exists_chart

end Novikov
