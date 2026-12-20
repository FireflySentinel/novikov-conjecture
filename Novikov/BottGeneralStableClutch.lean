module

public import Novikov.BottStableClutchEnd

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

variable {R ι κ μ ν : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]

local notation "D" => Matrix ((ι⊕κ)⊕(μ⊕ν)) ((ι⊕κ)⊕(μ⊕ν)) R

variable {P J : Matrix ι ι R} {Q K : Matrix κ κ R} {T L : Matrix μ μ R} {W M : Matrix ν ν R}
  {f : C(I×LoopCircle,Matrix ι ι R)} {g : C(I×LoopCircle,Matrix κ κ R)}
  {h : C(I×LoopCircle,Matrix μ μ R)} {k : C(I×LoopCircle,Matrix ν ν R)}

set_option backward.isDefEq.respectTransparency false in
theorem generalStableClutch_path (S : D) (hS : S*S=1)
    (hSJ : star S*blockPair (blockPair J K) (blockPair L M)*S=blockPair (blockPair J K) (blockPair L M))
    (a : CylinderTransport P J f) (b : CylinderTransport Q K g)
    (c : CylinderTransport T L h) (d : CylinderTransport W M k)
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (y : RelativePair (ContinuousMap.const LoopCircle K))
    (z : RelativePair (ContinuousMap.const LoopCircle L)) (w : RelativePair (ContinuousMap.const LoopCircle M))
    (hx : ∀ t,x.u t=projectedUnitary (a.U (1,t)) P)
    (hy : ∀ t,y.u t=projectedUnitary (b.U (1,t)) Q)
    (hz : ∀ t,z.u t=projectedUnitary (c.U (1,t)) T)
    (hw : ∀ t,w.u t=projectedUnitary (d.U (1,t)) W)
    (hBase : S*leftBlock (blockPair P Q)*S=rightBlock (blockPair T W))
    (hP : (rightBlock (ι:=ι⊕κ) (blockPair T W))*(rightBlock (ι:=ι⊕κ) (blockPair T W))=rightBlock (ι:=ι⊕κ) (blockPair T W))
    (hJ : star (blockPair (blockPair J K) (blockPair L M))=blockPair (blockPair J K) (blockPair L M))
    (hJJ : blockPair (blockPair J K) (blockPair L M)*blockPair (blockPair J K) (blockPair L M)=1)
    (hPJ : star (rightBlock (ι:=ι⊕κ) (blockPair T W))*blockPair (blockPair J K) (blockPair L M)=
      blockPair (blockPair J K) (blockPair L M)*rightBlock (ι:=ι⊕κ) (blockPair T W))
    (F : C(I×(I×LoopCircle),D)) (hF : ∀ v,F v*F v=F v)
    (hFJ : ∀ v,star (F v)*blockPair (blockPair J K) (blockPair L M)=blockPair (blockPair J K) (blockPair L M)*F v)
    (hbottom : ∀ s t,F (s,0,t)=rightBlock (ι:=ι⊕κ) (blockPair T W))
    (htop : ∀ s t,F (s,1,t)=rightBlock (ι:=ι⊕κ) (blockPair T W))
    (hF0 : ∀ v,F (0,v)=blockFamily (ContinuousMap.const (I×LoopCircle) 0) (blockFamily h k) v)
    (hF1 : ∀ v,F (1,v)=S*blockFamily (blockFamily f g) (ContinuousMap.const (I×LoopCircle) 0) v*S) :
    Nonempty (Path (conjugateRelativePair
      (blockRelativePair (blockRelativePair x y) (RelativePair.one (ContinuousMap.const LoopCircle (blockPair L M)))) S hS hSJ)
      (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J K))) (blockRelativePair z w))) := by
  let : @ContinuousStar D (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)
  let A := ((a.block b).block (CylinderTransport.constant (0 : Matrix (μ⊕ν) (μ⊕ν) R) (blockPair L M))).conjugate S hS hSJ
  let B := (CylinderTransport.constant (0 : Matrix (ι⊕κ) (ι⊕κ) R) (blockPair J K)).block (c.block d)
  let P₀ := rightBlock (ι:=ι⊕κ) (blockPair T W)
  let J₀ := blockPair (blockPair J K) (blockPair L M)
  have hU₀ (v : I×LoopCircle) : B.U v*P₀=F (0,v)*B.U v := by
    rw [hF0]; exact B.transports v
  have hU₁ (v : I×LoopCircle) : A.U v*P₀=F (1,v)*A.U v := by
    change A.U v*rightBlock (ι:=ι⊕κ) (blockPair T W)=F (1,v)*A.U v
    rw [← hBase,hF1]; exact A.transports v
  have hUP₀ (t : LoopCircle) : Commute (B.U (1,t)) P₀ := by
    change B.U (1,t)*P₀=P₀*B.U (1,t)
    rw [hU₀,htop]
  have hUP₁ (t : LoopCircle) : Commute (A.U (1,t)) P₀ := by
    change A.U (1,t)*P₀=P₀*A.U (1,t)
    rw [hU₁,htop]
  obtain ⟨path⟩ := clutchPair_path_compare P₀ hP J₀ hJ hJJ hPJ F hF hFJ hbottom htop
    B.U B.V A.U A.V B.inverse A.inverse hU₀ hU₁ B.unitary A.unitary B.bottom A.bottom hUP₀ hUP₁
  have hA : clutchPair P₀ J₀ hP hPJ A.U A.V A.inverse hUP₁ A.unitary hJ hJJ =
      conjugateRelativePair (blockRelativePair (blockRelativePair x y)
        (RelativePair.one (ContinuousMap.const LoopCircle (blockPair L M)))) S hS hSJ := by
    apply RelativePair.ext_u
    apply ContinuousMap.ext
    intro t
    rw [clutchPair_u]
    change projectedUnitary (S*fromBlocks (fromBlocks (a.U (1,t)) 0 0 (b.U (1,t))) 0 0 (1 : Matrix (μ⊕ν) (μ⊕ν) R)*S)
      (rightBlock (ι:=ι⊕κ) (blockPair T W))=_
    rw [← hBase,projectedUnitary_fixedConjugation S hS]
    change S*projectedUnitary (fromBlocks (fromBlocks (a.U (1,t)) 0 0 (b.U (1,t))) 0 0 (1:Matrix (μ⊕ν) (μ⊕ν) R))
      (fromBlocks (fromBlocks P 0 0 Q) 0 0 (0:Matrix (μ⊕ν) (μ⊕ν) R))*S=_
    rw [projectedUnitary_block,projectedUnitary_block,projectedUnitary_zero,← hx,← hy]
    rfl
  have hB : clutchPair P₀ J₀ hP hPJ B.U B.V B.inverse hUP₀ B.unitary hJ hJJ =
      blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J K))) (blockRelativePair z w) := by
    apply RelativePair.ext_u
    apply ContinuousMap.ext
    intro t
    rw [clutchPair_u]
    change projectedUnitary (fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0
      (fromBlocks (c.U (1,t)) 0 0 (d.U (1,t)))) (fromBlocks (0:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks T 0 0 W))=_
    rw [projectedUnitary_block,projectedUnitary_block,projectedUnitary_zero,← hz,← hw]
    rfl
  exact ⟨by rwa [← hA,← hB]⟩

end Novikov.BottIndex

namespace Novikov.BottIndex

open Cut BottPeriodicity HermitianFormData

variable {R ι μ : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R] [NormedAlgebra ℂ R] [StarModule ℂ R]
    [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

abbrev GeneralStableIndex (ι μ : Type*) (r s : ℕ) := (ι⊕(Fin r⊕Fin r))⊕(μ⊕(Fin s⊕Fin s))

local instance generalStableDecEq (r s : ℕ) : DecidableEq (GeneralStableIndex ι μ r s) :=
  @instDecidableEqSum (ι⊕(Fin r⊕Fin r)) (μ⊕(Fin s⊕Fin s))
    (@instDecidableEqSum ι (Fin r⊕Fin r) inferInstance inferInstance)
    (@instDecidableEqSum μ (Fin s⊕Fin s) inferInstance inferInstance)

def generalStablePairing (J : Matrix ι ι R) (L : Matrix μ μ R) (r s : ℕ) :
    Matrix (GeneralStableIndex ι μ r s) (GeneralStableIndex ι μ r s) R :=
  blockPair (blockPair J freeHyperbolicPairing) (blockPair L freeHyperbolicPairing)

set_option backward.isDefEq.respectTransparency false in
def StableClutchData (J : Matrix ι ι R) (L : Matrix μ μ R)
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (z : RelativePair (ContinuousMap.const LoopCircle L)) : Prop :=
  ∃ (r s : ℕ) (S : Matrix (GeneralStableIndex ι μ r s) (GeneralStableIndex ι μ r s) R)
    (hS : S*S=1) (hSJ : star S*generalStablePairing J L r s*S=generalStablePairing J L r s)
    (y : RelativePair (ContinuousMap.const LoopCircle (freeHyperbolicPairing : Matrix (Fin r⊕Fin r) (Fin r⊕Fin r) R)))
    (w : RelativePair (ContinuousMap.const LoopCircle (freeHyperbolicPairing : Matrix (Fin s⊕Fin s) (Fin s⊕Fin s) R))),
    (∀ t, Commute hyperbolicFlip (y.u t)) ∧
    (∀ t, Commute hyperbolicFlip (y.v t)) ∧
    (∀ t, Commute hyperbolicFlip (w.u t)) ∧
    (∀ t, Commute hyperbolicFlip (w.v t)) ∧
    Nonempty (Path (conjugateRelativePair (blockRelativePair (blockRelativePair x y)
      (RelativePair.one (ContinuousMap.const LoopCircle (blockPair L
        (freeHyperbolicPairing : Matrix (Fin s⊕Fin s) (Fin s⊕Fin s) R))))) S hS hSJ)
      (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J
          (freeHyperbolicPairing : Matrix (Fin r⊕Fin r) (Fin r⊕Fin r) R)))) (blockRelativePair z w)))

set_option backward.isDefEq.respectTransparency false in
theorem stableEq_clutch_path
    (p : Matrix ι ι C(Sphere,R)) (J : Matrix ι ι R)
    (q : Matrix μ μ C(Sphere,R)) (L : Matrix μ μ R)
    (hp : p*p=p) (hJ : (J.map (constantStar Sphere R))ᴴ=J.map (constantStar Sphere R))
    (hJJ : J.map (constantStar Sphere R)*J.map (constantStar Sphere R)=1)
    (hpJ : pᴴ*J.map (constantStar Sphere R)=J.map (constantStar Sphere R)*p)
    (hq : q*q=q) (hL : (L.map (constantStar Sphere R))ᴴ=L.map (constantStar Sphere R))
    (hLL : L.map (constantStar Sphere R)*L.map (constantStar Sphere R)=1)
    (hqL : qᴴ*L.map (constantStar Sphere R)=L.map (constantStar Sphere R)*q)
    (hEq : StableEq (projectionForm p (J.map (constantStar Sphere R)) hp hJ hJJ hpJ)
      (projectionForm q (L.map (constantStar Sphere R)) hq hL hLL hqL))
    (a : CylinderTransport (p.map (evaluationStar Sphere R OnePoint.infty)) J (sphereCylinder (evaluateMatrixFamily p)))
    (c : CylinderTransport (q.map (evaluationStar Sphere R OnePoint.infty)) L (sphereCylinder (evaluateMatrixFamily q)))
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (z : RelativePair (ContinuousMap.const LoopCircle L))
    (hx : ∀ t,x.u t=projectedUnitary (a.U (1,t)) (p.map (evaluationStar Sphere R OnePoint.infty)))
    (hz : ∀ t,z.u t=projectedUnitary (c.U (1,t)) (q.map (evaluationStar Sphere R OnePoint.infty))) :
    StableClutchData J L x z := by
  obtain ⟨H,N,⟨e⟩⟩ := stableEq_stabilizedProjection_isometry p (J.map (constantStar Sphere R))
    q (L.map (constantStar Sphere R)) hp hJ hJJ hpJ hq hL hLL hqL hEq
  let P := stabilizedProjection p H
  let Q := stabilizedProjection q N
  let K : Matrix (Fin H.size⊕Fin H.size) (Fin H.size⊕Fin H.size) R := freeHyperbolicPairing
  let M : Matrix (Fin N.size⊕Fin N.size) (Fin N.size⊕Fin N.size) R := freeHyperbolicPairing
  let J₁ := blockPair J K
  let J₂ := blockPair L M
  have he₁ : stabilizedPairing (J.map (constantStar Sphere R)) H=J₁.map (constantStar Sphere R) :=
    stabilizedPairing_constant J H
  have he₂ : stabilizedPairing (L.map (constantStar Sphere R)) N=J₂.map (constantStar Sphere R) :=
    stabilizedPairing_constant L N
  have hP : P*P=P := stabilizedProjection_sq p hp H
  have hQ : Q*Q=Q := stabilizedProjection_sq q hq N
  have hJ₁ : (J₁.map (constantStar Sphere R))ᴴ=J₁.map (constantStar Sphere R) := by
    rw [← he₁]; exact stabilizedPairing_star _ hJ H
  have hJJ₁ : J₁.map (constantStar Sphere R)*J₁.map (constantStar Sphere R)=1 := by
    rw [← he₁]; exact stabilizedPairing_sq _ hJJ H
  have hPJ₁ : Pᴴ*J₁.map (constantStar Sphere R)=J₁.map (constantStar Sphere R)*P := by
    rw [← he₁]; exact stabilizedProjection_orthogonal p _ hpJ H
  have hJ₂ : (J₂.map (constantStar Sphere R))ᴴ=J₂.map (constantStar Sphere R) := by
    rw [← he₂]; exact stabilizedPairing_star _ hL N
  have hJJ₂ : J₂.map (constantStar Sphere R)*J₂.map (constantStar Sphere R)=1 := by
    rw [← he₂]; exact stabilizedPairing_sq _ hLL N
  have hQJ₂ : Qᴴ*J₂.map (constantStar Sphere R)=J₂.map (constantStar Sphere R)*Q := by
    rw [← he₂]; exact stabilizedProjection_orthogonal q _ hqL N
  have hform₁ : projectionForm P (J₁.map (constantStar Sphere R)) hP hJ₁ hJJ₁ hPJ₁ =
      projectionForm P (stabilizedPairing (J.map (constantStar Sphere R)) H) hP
        (stabilizedPairing_star _ hJ H) (stabilizedPairing_sq _ hJJ H)
        (stabilizedProjection_orthogonal p _ hpJ H) := by
    apply HermitianFormData.ext'
    · rfl
    · change J₁.map (constantStar Sphere R)*P=_
      rw [← he₁]; rfl
    · change P*J₁.map (constantStar Sphere R)=_
      rw [← he₁]; rfl
  have hform₂ : projectionForm Q (J₂.map (constantStar Sphere R)) hQ hJ₂ hJJ₂ hQJ₂ =
      projectionForm Q (stabilizedPairing (L.map (constantStar Sphere R)) N) hQ
        (stabilizedPairing_star _ hL N) (stabilizedPairing_sq _ hLL N)
        (stabilizedProjection_orthogonal q _ hqL N) := by
    apply HermitianFormData.ext'
    · rfl
    · change J₂.map (constantStar Sphere R)*Q=_
      rw [← he₂]; rfl
    · change Q*J₂.map (constantStar Sphere R)=_
      rw [← he₂]; rfl
  let e' : (projectionForm P (J₁.map (constantStar Sphere R)) hP hJ₁ hJJ₁ hPJ₁).Isometry
      (projectionForm Q (J₂.map (constantStar Sphere R)) hQ hJ₂ hJJ₂ hQJ₂) := by
    rw [hform₁,hform₂]; exact e
  obtain ⟨F,hF,hFJ,hF0,hF1,hFb⟩ := relativeProjectionHomotopy_of_isometry P J₁ Q J₂ hP hJ₁ hJJ₁ hPJ₁
    hQ hJ₂ hJJ₂ hQJ₂ e' OnePoint.infty
  let ev := evaluationStar Sphere R (OnePoint.infty : Sphere)
  let S : Matrix (GeneralStableIndex ι μ H.size N.size) (GeneralStableIndex ι μ H.size N.size) R :=
    exchange (e'.backward.map ev) (e'.forward.map ev)
  have hS : S*S=1 := by
    have he := congrArg (fun M => M.map ev) (projectionIsometry_exchange_sq P (J₁.map (constantStar Sphere R))
      Q (J₂.map (constantStar Sphere R)) hP hJ₁ hJJ₁ hPJ₁ hQ hJ₂ hJJ₂ hQJ₂ e')
    rw [Matrix.map_mul,map_exchange ev (by rfl)] at he
    refine he.trans ?_
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij,ev,evaluationStar]
    rfl
  have hSJ : Sᴴ*blockPair J₁ J₂=blockPair J₁ J₂*S := by
    have he := congrArg (fun M => M.map ev) (projectionIsometry_exchange_orthogonal P (J₁.map (constantStar Sphere R))
      Q (J₂.map (constantStar Sphere R)) hP hJ₁ hJJ₁ hPJ₁ hQ hJ₂ hJJ₂ hQJ₂ e')
    rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose,map_exchange ev (by rfl)] at he
    have hEval : (blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R))).map ev=blockPair J₁ J₂ := by
      ext (i|i) (j|j) <;> rfl
    simpa only [hEval] using he
  have hSunitary : star S*generalStablePairing J L H.size N.size*S=generalStablePairing J L H.size N.size := by
    change Sᴴ*blockPair J₁ J₂*S=blockPair J₁ J₂
    rw [hSJ,mul_assoc,hS,mul_one]
  let p₀ := p.map ev
  let q₀ := q.map ev
  let PH := evaluateMatrixFamily H.projection
  let PN := evaluateMatrixFamily N.projection
  let pH := hyperbolicProjection (PH OnePoint.infty)
  let qN := hyperbolicProjection (PN OnePoint.infty)
  have hPeval (t : Sphere) : P.map (evaluationStar Sphere R t)=blockPair (p.map (evaluationStar Sphere R t)) (hyperbolicProjection (PH t)) := by
    change (blockPair p (hyperbolicProjection H.projection)).map (evaluationStar Sphere R t)=_
    rw [map_blockPair]
    congr 1
    simp [hyperbolicProjection,fromBlocks_map,map_conjTranspose,PH,evaluateMatrixFamily]
  have hQeval (t : Sphere) : Q.map (evaluationStar Sphere R t)=blockPair (q.map (evaluationStar Sphere R t)) (hyperbolicProjection (PN t)) := by
    change (blockPair q (hyperbolicProjection N.projection)).map (evaluationStar Sphere R t)=_
    rw [map_blockPair]
    congr 1
    simp [hyperbolicProjection,fromBlocks_map,map_conjTranspose,PN,evaluateMatrixFamily]
  have hBase : S*leftBlock (blockPair p₀ pH)*S=rightBlock (blockPair q₀ qN) := by
    have he := (hF1 (OnePoint.infty : Sphere)).symm.trans (hFb 1)
    rw [hPeval,hQeval] at he
    exact he
  have hPH (t : Sphere) : PH t*PH t=PH t := by
    change H.projection.map (evaluationStar Sphere R t)*H.projection.map (evaluationStar Sphere R t)=_
    rw [← Matrix.map_mul,H.projection_sq]
    rfl
  have hPN (t : Sphere) : PN t*PN t=PN t := by
    change N.projection.map (evaluationStar Sphere R t)*N.projection.map (evaluationStar Sphere R t)=_
    rw [← Matrix.map_mul,N.projection_sq]
    rfl
  let g₀ := sphereCylinder PH
  let k₀ := sphereCylinder PN
  have hg₀ (v : I×LoopCircle) : g₀ v*g₀ v=g₀ v := by
    rcases v with ⟨s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change sphereCylinder PH (s,(u:ℝ))*sphereCylinder PH (s,(u:ℝ))=_
    rw [sphereCylinder_apply]; exact hPH _
  have hk₀ (v : I×LoopCircle) : k₀ v*k₀ v=k₀ v := by
    rcases v with ⟨s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change sphereCylinder PN (s,(u:ℝ))*sphereCylinder PN (s,(u:ℝ))=_
    rw [sphereCylinder_apply]; exact hPN _
  obtain ⟨U,V,hUV,hU,hUJ,hU0,_,hUE,hVE⟩ := exists_hyperbolic_projection_transport g₀ hg₀
  obtain ⟨U',V',hUV',hU',hUJ',hU0',_,hUE',hVE'⟩ := exists_hyperbolic_projection_transport k₀ hk₀
  let g := hyperbolicProjectionFamily g₀
  let k := hyperbolicProjectionFamily k₀
  let b : CylinderTransport pH K g :=
    { U := U, V := V, inverse := hUV, unitary := hUJ, bottom := hU0
      transports := fun v => by
        have he := hU v
        change U v*hyperbolicProjection (sphereCylinder PH (0,v.2))=g v*U v at he
        rw [sphereCylinder_bottom] at he
        exact he }
  let d : CylinderTransport qN M k :=
    { U := U', V := V', inverse := hUV', unitary := hUJ', bottom := hU0'
      transports := fun v => by
        have he := hU' v
        change U' v*hyperbolicProjection (sphereCylinder PN (0,v.2))=k v*U' v at he
        rw [sphereCylinder_bottom] at he
        exact he }
  have hpH : pH*pH=pH := hyperbolicProjection_sq _ (hPH _)
  have hqN : qN*qN=qN := hyperbolicProjection_sq _ (hPN _)
  have hpHK : star pH*K=K*pH := by
    change (hyperbolicProjection (PH OnePoint.infty))ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*hyperbolicProjection (PH OnePoint.infty)
    simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hqNM : star qN*M=M*qN := by
    change (hyperbolicProjection (PN OnePoint.infty))ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*hyperbolicProjection (PN OnePoint.infty)
    simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hK : star K=K := freeHyperbolicPairing_star
  have hKK : K*K=1 := freeHyperbolicPairing_sq
  have hM : star M=M := freeHyperbolicPairing_star
  have hMM : M*M=1 := freeHyperbolicPairing_sq
  have htB (t : LoopCircle) : g (1,t)=pH := by
    change hyperbolicProjection (sphereCylinder PH (1,t))=_
    rw [sphereCylinder_top]
  have htD (t : LoopCircle) : k (1,t)=qN := by
    change hyperbolicProjection (sphereCylinder PN (1,t))=_
    rw [sphereCylinder_top]
  let y := b.clutch hpH hpHK hK hKK htB
  let w := d.clutch hqN hqNM hM hMM htD
  have hy := b.clutch_u hpH hpHK hK hKK htB
  have hw := d.clutch_u hqN hqNM hM hMM htD
  have hyu (t : LoopCircle) : Commute hyperbolicFlip (y.u t) := by
    change Commute hyperbolicFlip (projectedUnitary (U (1,t)) pH)
    apply hyperbolicFlip_commute
    exact ((hUE (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hyv (t : LoopCircle) : Commute hyperbolicFlip (y.v t) := by
    change Commute hyperbolicFlip (projectedUnitary (V (1,t)) pH)
    apply hyperbolicFlip_commute
    exact ((hVE (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hwu (t : LoopCircle) : Commute hyperbolicFlip (w.u t) := by
    change Commute hyperbolicFlip (projectedUnitary (U' (1,t)) qN)
    apply hyperbolicFlip_commute
    exact ((hUE' (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hwv (t : LoopCircle) : Commute hyperbolicFlip (w.v t) := by
    change Commute hyperbolicFlip (projectedUnitary (V' (1,t)) qN)
    apply hyperbolicFlip_commute
    exact ((hVE' (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  let Jbig := generalStablePairing J L H.size N.size
  let Pbig := rightBlock (ι:=ι⊕(Fin H.size⊕Fin H.size)) (blockPair q₀ qN)
  have hEvalPair : (blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R))).map ev=Jbig := by
    ext (i|i) (j|j) <;> rfl
  have hJbig : star Jbig=Jbig := by
    have he : (blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R)))ᴴ=
        blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R)) := by
      simp [blockPair,fromBlocks_conjTranspose,hJ₁,hJ₂]
    have hm := congrArg (fun M => M.map ev) he
    rw [map_conjTranspose,hEvalPair] at hm
    exact hm
  have hJJbig : Jbig*Jbig=1 := by
    have he : blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R))*
        blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R))=1 := by
      simp [blockPair,fromBlocks_multiply,hJJ₁,hJJ₂]
    have hm := congrArg (fun M => M.map ev) he
    rw [Matrix.map_mul,hEvalPair] at hm
    refine hm.trans ?_
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij,ev,evaluationStar]
    rfl
  have hPbig : Pbig*Pbig=Pbig := by
    have hh : q₀*q₀=q₀ := by change q.map ev*q.map ev=q.map ev; rw [← Matrix.map_mul,hq]
    simp [Pbig,rightBlock,blockPair,fromBlocks_multiply,hh,hqN]
  have hq₀L : q₀ᴴ*L=L*q₀ := by
    have hm := congrArg (fun M => M.map ev) hqL
    rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose] at hm
    exact hm
  have hPJbig : star Pbig*Jbig=Jbig*Pbig := by
    change Pbigᴴ*Jbig=Jbig*Pbig
    simp [Pbig,Jbig,rightBlock,generalStablePairing,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply,hq₀L]
    exact hqNM
  let Fcy := sphereCylinderFamily F
  have hFc (v : I×(I×LoopCircle)) : Fcy v*Fcy v=Fcy v := by
    rcases v with ⟨r,s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change sphereCylinderFamily F (r,s,(u:ℝ))*sphereCylinderFamily F (r,s,(u:ℝ))=_
    rw [sphereCylinderFamily_apply]; exact hF _
  have hFcJ (v : I×(I×LoopCircle)) : star (Fcy v)*Jbig=Jbig*Fcy v := by
    rcases v with ⟨r,s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change star (sphereCylinderFamily F (r,s,(u:ℝ)))*Jbig=Jbig*sphereCylinderFamily F (r,s,(u:ℝ))
    rw [sphereCylinderFamily_apply]; exact hFJ _
  have hFcb (r : I) (t : LoopCircle) : Fcy (r,0,t)=Pbig := by
    change sphereCylinderFamily F (r,0,t)=_
    rw [sphereCylinderFamily_bottom,hFb,hQeval]
  have hFct (r : I) (t : LoopCircle) : Fcy (r,1,t)=Pbig := by
    change sphereCylinderFamily F (r,1,t)=_
    rw [sphereCylinderFamily_top,hFb,hQeval]
  have hFc0 (v : I×LoopCircle) : Fcy (0,v)=blockFamily (ContinuousMap.const (I×LoopCircle) 0)
      (blockFamily (sphereCylinder (evaluateMatrixFamily q)) k) v := by
    rcases v with ⟨s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change sphereCylinderFamily F (0,s,(u:ℝ))=_
    rw [sphereCylinderFamily_apply,hF0,hQeval]
    change rightBlock (blockPair (q.map (evaluationStar Sphere R (squareToSphere (u,s)))) (hyperbolicProjection (PN (squareToSphere (u,s)))))=
      rightBlock (blockPair (sphereCylinder (evaluateMatrixFamily q) (s,(u:ℝ))) (hyperbolicProjection (sphereCylinder PN (s,(u:ℝ)))))
    rw [sphereCylinder_apply,sphereCylinder_apply]
    rfl
  have hFc1 (v : I×LoopCircle) : Fcy (1,v)=S*blockFamily (blockFamily (sphereCylinder (evaluateMatrixFamily p)) g)
      (ContinuousMap.const (I×LoopCircle) 0) v*S := by
    rcases v with ⟨s,t⟩
    obtain ⟨u,rfl⟩ := loopCircle_surjective t
    change sphereCylinderFamily F (1,s,(u:ℝ))=_
    rw [sphereCylinderFamily_apply,hF1,hPeval]
    change S*leftBlock (blockPair (p.map (evaluationStar Sphere R (squareToSphere (u,s)))) (hyperbolicProjection (PH (squareToSphere (u,s)))))*S=
      S*leftBlock (blockPair (sphereCylinder (evaluateMatrixFamily p) (s,(u:ℝ))) (hyperbolicProjection (sphereCylinder PH (s,(u:ℝ)))))*S
    rw [sphereCylinder_apply,sphereCylinder_apply]
    rfl
  obtain ⟨path⟩ := generalStableClutch_path S hS hSunitary a b c d x y z w hx hy hz hw hBase hPbig hJbig hJJbig hPJbig
    Fcy hFc hFcJ hFcb hFct hFc0 hFc1
  exact ⟨H.size,N.size,S,hS,hSunitary,y,w,hyu,hyv,hwu,hwv,⟨path⟩⟩

end Novikov.BottIndex
