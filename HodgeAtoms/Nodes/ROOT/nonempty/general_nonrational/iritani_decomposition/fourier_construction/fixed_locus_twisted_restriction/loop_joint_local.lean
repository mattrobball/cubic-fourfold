module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_joint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_basis
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
set_option quotPrecheck false
local notation "DMs" X:arg => (show IsDeligneMumford (schemeStack X) from algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
local notation "IncAt" t:arg => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({t} : Set _))))
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
local notation "HAt" X:arg => DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)
local notation "rh" φ:arg => Spec.map (CommRingCat.ofHom φ)
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

variable {C M : StackOver Ground} {π : StackOver.Hom C M}
    {A : GWSmoothingAmbient π}
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R : CommRingCat.{0}}
    {t : St[schemeStack (Spec R)] ⟶ St[Q]} {H : BigJFixedMarkedChart A z t}

local notation "Z₀" U => pullback (BigJFixedChartModel.g U) A.inclusion
local notation "s₀" U => pullback.snd (BigJFixedChartModel.g U) A.inclusion
local notation "n₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ (id (α := St[schemeStack A.locus] ⟶ St[A.nodes.X]) A.toNodes)
local notation "j₀" U => (BigJFixedChartModel.l U ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {BigJFixedChartModel.r U}))))
local notation "v₀" => ((show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≫ (show St[A.total.X] ⟶ St[A.base.X] from A.family.left))
local notation "b₀" U => sm(BigJFixedChartModel.b U;Spec (BigJFixedChartModel.P U),A.chart.base) ≫
  (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)
local notation "W₀[" U "," O "," E "," hK "]" => BigJFixedAffineFrame A.nodesDM.1 A.baseDM.1.isAlgebraicStack v₀ E
  hK (BigJFixedChartModel.P U) (BigJFixedChartModel.r U) (Z₀ U) (n₀ U) (b₀ U)
  (BigJFixedChartModel.l U) (bigJFixed_origin_unwrap (show St[schemeStack (Z₀ U)] ⟶ St[schemeStack (Spec (BigJFixedChartModel.P U))] from schemeStackMap (j₀ U)) (BigJFixedOriginModel.B O))
/- The parameter map of the origin of the chart model, the test point of the
simultaneous refinement, its parameter map and the two coordinate changes. -/
local notation "JU[" U "]" => (show Sch (Z₀ U) ⟶ Sch (Spec (.of (BigJFixedChartModel.P U))) from
  schemeStackMap (BigJFixedChartModel.l U ≫ IncAt (BigJFixedChartModel.r U)))
local notation "pt[" U "," L "]" => ((BigJFixedSmoothJoint.E L ≫ 𝟙 _) ≫ BigJFixedChartModel.a U)
local notation "gp[" U "," L "]" => (show Sch (Spec (BigJFixedSmoothJoint.T L)) ⟶ Sch (Z₀ U) from
  schemeStackMap pt[U,L])
local notation "sK[" L "]" => (show Sch (Spec (BigJFixedSmoothJoint.T L)) ⟶
  Sch (Spec (.of (BigJFixedSmoothJoint.L L))) from schemeStackMap (rh (BigJFixedSmoothJoint.k L)))
local notation "mr[" U "," L "," φ "]" => (show Sch (Spec (.of (BigJFixedSmoothJoint.L L))) ⟶
  Sch (Spec (.of (BigJFixedChartModel.P U))) from schemeStackMap (rh φ))

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On a simultaneous refinement of a marked chart with itself, the two
coordinate changes of the parameter act on the framed top cotangent homology
of the test point by the unit of the refinement. -/
theorem bigJFixed_loop_joint_local (E : RelativeDmCotangentPresentation v₀)
    (hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
    (U : BigJFixedChartModel A c e H) (O : BigJFixedOriginModel U) (w : W₀[U,O,E,hK])
    {C' B' : StackInGroupoids.{0}} {q : St[C'] ⟶ St[B']}
    {l : St[schemeStack A.chart.base] ⟶ St[B']} {v : St[schemeStack A.chart.curve] ⟶ St[C']}
    {d : v ≫ q ≅ sm(A.chart.family;A.chart.curve,A.chart.base) ≫ l}
    {η : sm(𝟙 (Spec R) ≫ H.a ≫ A.inclusion;Spec R,A.chart.curve) ≫ v ≅
      sm(𝟙 (Spec R) ≫ H.a ≫ A.inclusion;Spec R,A.chart.curve) ≫ v}
    (L : BigJFixedSmoothJoint A U U (𝟙 _) (𝟙 _) q l v d η)
    (P : RelativeDmCotangentPresentation sK[L]) :
    let hT := DMs (Spec L.T)
    let Hh := HAt (schemeStack (Spec L.T))
    let V' := IdAt (Spec L.T)
    ∃ (c₁ : gp[U,L] ≫ JU[U] ≅ sK[L] ≫ mr[U,L,L.φ₁])
      (c₂ : gp[U,L] ≫ JU[U] ≅ sK[L] ≫ mr[U,L,L.φ₂])
      (F : 𝟙_ _ ≅ Hh.obj ((dmStackDerivedPullback gp[U,L] (DMs (Z₀ U)) hT).obj
          ((BigJFixedOriginFrame.J w).cotangentObject (DMs (Z₀ U))
            (DMs (Spec (.of U.P))).isAlgebraicStack)))
      (δ : 𝟙_ (DifferentialStackModules (schemeStack (Spec L.T))) ⟶ 𝟙_ _),
      δ.val.app (op V') (1 : (structureSheafCommRing (Sch (Spec L.T))).obj.obj (op V')) =
      (toSheafify (etaleTopology (Sch (Spec L.T))) (structurePresheaf (Sch (Spec L.T)))).app (op V')
        ((representedGlobalSectionsEvaluation (Spec L.T)).symm ((Scheme.ΓSpecIso L.T).inv (L.k L.m))) ∧
      F.hom ≫ Hh.map (RelativeDmCotangentDescent (DMs (Z₀ U)) hT
          (DMs (Spec (.of U.P))).isAlgebraicStack (DMs (Spec (.of L.L))).isAlgebraicStack
          JU[U] sK[L] gp[U,L] mr[U,L,L.φ₂] c₂ (BigJFixedOriginFrame.J w) P).val =
        δ ≫ F.hom ≫ Hh.map (RelativeDmCotangentDescent (DMs (Z₀ U)) hT
          (DMs (Spec (.of U.P))).isAlgebraicStack (DMs (Spec (.of L.L))).isAlgebraicStack
          JU[U] sK[L] gp[U,L] mr[U,L,L.φ₁] c₁ (BigJFixedOriginFrame.J w) P).val := by
  intro hT Hh V'
  have hη₁ : L.θ₁ ≫ (U.l ≫ IncAt U.r) = (L.l ≫ IncAt L.t) ≫ rh L.φ₁ := by
    rw [reassoc_of% L.hθ₁, L.hh₁, Category.assoc]
  have hη₂ : L.θ₂ ≫ (U.l ≫ IncAt U.r) = (L.l ≫ IncAt L.t) ≫ rh L.φ₂ := by
    rw [reassoc_of% L.hθ₂, L.hh₂, Category.assoc]
  have hc₁ : pt[U,L] ≫ (U.l ≫ IncAt U.r) = rh L.k ≫ rh L.φ₁ := by
    rw [← L.hv₁, ← L.hk]
    simp only [Category.assoc]
    rw [reassoc_of% L.hθ₁, L.hh₁]
  have hc₂ : pt[U,L] ≫ (U.l ≫ IncAt U.r) = rh L.k ≫ rh L.φ₂ := by
    rw [← L.hv₂, ← L.hk]
    simp only [Category.assoc]
    rw [reassoc_of% L.hθ₂, L.hh₂]
  have c₁ : gp[U,L] ≫ JU[U] ≅ sK[L] ≫ mr[U,L,L.φ₁] :=
    eqToIso ((schemeStackMap_comp_eq _ _).symm.trans
      ((congrArg schemeStackMap hc₁).trans (schemeStackMap_comp_eq _ _)))
  have c₂ : gp[U,L] ≫ JU[U] ≅ sK[L] ≫ mr[U,L,L.φ₂] :=
    eqToIso ((schemeStackMap_comp_eq _ _).symm.trans
      ((congrArg schemeStackMap hc₂).trans (schemeStackMap_comp_eq _ _)))
  have η₁ : (show Sch L.W ⟶ Sch (Z₀ U) from schemeStackMap L.θ₁) ≫ JU[U] ≅
      (show Sch L.W ⟶ Sch (Spec (.of L.L)) from schemeStackMap (L.l ≫ IncAt L.t)) ≫
        mr[U,L,L.φ₁] :=
    eqToIso ((schemeStackMap_comp_eq _ _).symm.trans
      ((congrArg schemeStackMap hη₁).trans (schemeStackMap_comp_eq _ _)))
  have η₂ : (show Sch L.W ⟶ Sch (Z₀ U) from schemeStackMap L.θ₂) ≫ JU[U] ≅
      (show Sch L.W ⟶ Sch (Spec (.of L.L)) from schemeStackMap (L.l ≫ IncAt L.t)) ≫
        mr[U,L,L.φ₂] :=
    eqToIso ((schemeStackMap_comp_eq _ _).symm.trans
      ((congrArg schemeStackMap hη₂).trans (schemeStackMap_comp_eq _ _)))
  have ee : (show Sch (Spec L.T) ⟶ Sch L.W from schemeStackMap L.v) ≫
      (show Sch L.W ⟶ Sch (Spec (.of L.L)) from schemeStackMap (L.l ≫ IncAt L.t)) ≅
      sK[L] ≫ 𝟙 _ :=
    eqToIso ((schemeStackMap_comp_eq _ _).symm.trans
      (congrArg schemeStackMap ((Category.assoc _ _ _).symm.trans L.hk))) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) sK[L]).symm
  have key := bigJFixed_loop_local A.nodesDM.1 A.baseDM.1.isAlgebraicStack v₀ E hK
    U.r (Z₀ U) (n₀ U) (b₀ U) U.l
    (bigJFixed_origin_unwrap (show St[schemeStack (Z₀ U)] ⟶ St[schemeStack (Spec U.P)] from
      schemeStackMap (j₀ U)) O.B) w
    L.t L.W L.l L.reg L.hl L.m L.φ₁ L.hφ₁ L.h₁ L.hh₁ L.θ₁ L.hθ₁ η₁
    L.φ₂ L.hφ₂ L.h₂ L.hh₂ L.θ₂ L.hθ₂ η₂
    L.T pt[U,L] L.v L.k L.hk L.hv₁ L.hv₂ sK[L] ee c₁ c₂ P
  exact ⟨c₁, c₂, key⟩
end HodgeAtoms.Stack
