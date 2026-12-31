module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartConormalModuleMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- On a quotient of ring sheaves, the degree-minus-one conormal comparison
sends the polynomial-resolution cycle of each kernel section to the class
of that section under extension of scalars. -/
def isCotangentConormalTruncation
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧) : Prop :=
  let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
  let AMod := SheafOfModules.{w} (ringCatSheaf A)
  let BMod := SheafOfModules.{w} (ringCatSheaf B)
  let K : AMod := cotangentKernelInSourceRing φ
  let Q : BMod := cotangentKernelInQuotientRing φ
  let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app K
  let L := cotangentCochainComplexOfSheafMap φ
  let H := DerivedCategory.homologyFunctor BMod (-1)
  let shift := ((DerivedCategory.singleFunctors BMod).shiftIso 1 (-1) 0 (by simp)).app Q
  let trunc := (DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj L)
  let comparison := L.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors BMod (-1)).inv.app L ≫
    H.map (trunc ≫ e.hom ≫ shift.hom) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso BMod (-1)).hom.app Q
  ∀ (V : C) (s : K.val.obj (op V)),
    ∃ z : (L.cycles (-1)).val.obj (op V),
      (L.iCycles (-1)).val.app (op V) z =
        cotangentConormalCycleValue φ V
          ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s) ∧
      comparison.val.app (op V) z = η.val.app (op V) s

end

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))


set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison of the realization on the small étale site. -/
def chartRealizationUnitIso (P : Scheme.{u}) :
    (normalChartEtaleModule P).obj (SheafOfModules.unit P.ringCatSheaf) ≅
      SheafOfModules.unit (ringCatSheaf (EtaleRing P)) := by
  let R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1
  let ε := etaleZariskiRingedToposMorphism P
  letI := Sheaf.modulePullbackMonoidal R (EtaleRing P) ε
  let liftUnit : (nativeZariskiModuleLift P).obj (SheafOfModules.unit P.ringCatSheaf) ≅
      SheafOfModules.unit (ringCatSheaf R) :=
    TauCeti.SheafOfModules.sheafificationUnitIso R
  exact (Sheaf.modulePullback.{u+1} R (EtaleRing P) ε).mapIso liftUnit ≪≫
    (Functor.Monoidal.εIso _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison of inverse image before extending scalars. -/
def chartInverseImageUnit {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    F.obj (SheafOfModules.unit (ringCatSheaf (EtaleRing P))) ≅ SheafOfModules.unit (ringCatSheaf A) := by
  intro hP hU g A inverseImage F
  letI := Sheaf.modulePullbackMonoidal (EtaleRing P) A inverseImage
  exact (Functor.Monoidal.εIso F).symm

set_option backward.isDefEq.respectTransparency false in
/-- The realized ideal included in the inverse image of the ambient structure sheaf. -/
def chartCotangentIdealInclusion {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    F.obj ((normalChartEtaleModule P).obj i.ker.sheaf) ⟶ SheafOfModules.unit (ringCatSheaf A) := by
  intro hP hU g A inverseImage F
  exact F.map ((normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom) ≫
    (chartInverseImageUnit i).hom

set_option backward.isDefEq.respectTransparency false in
/-- The conormal ideal on the étale source is identified by the pulled-back
inclusion of the ambient ideal into the inverse-image structure sheaf. -/
def isChartCotangentKernelComparison {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    (F.obj ((normalChartEtaleModule P).obj i.ker.sheaf) ≅
      cotangentKernelInSourceRing.{u + 1} g.structureMap) → Prop := by
  intro hP hU g A inverseImage F e
  let φ := g.structureMap
  let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u+1} _).inv.app (ringCatSheaf (EtaleRing U))
  exact e.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u+1} (F := 𝟭 _) ψ) =
    chartCotangentIdealInclusion i





set_option backward.isDefEq.respectTransparency false in
/-- Normalize the immersion end by the kernel inclusion of the chart,
the conormal classes in the polynomial resolution, and the étale realization
of the geometric conormal module. -/
def isChartConormalEnd {U P : Scheme.{u}} (i : U ⟶ P)
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (realization : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    ((τ.truncGE (-1)).obj (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor D 0).obj M)⟦(1 : ℤ)⟧) → Prop := by
  intro hP hU D τ comparison
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
  let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
  let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
  let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
  let G := Sheaf.modulePullback.{u+1} _ _ g
  let IE := (normalChartEtaleModule P).obj i.ker.sheaf
  let K := cotangentKernelInSourceRing.{u+1} g.structureMap
  let Q := cotangentKernelInQuotientRing.{u+1} g.structureMap
  let L := cotangentCochainComplexOfSheafMap.{u+1} g.structureMap
  let S := DerivedCategory.singleFunctor D 0
  exact ∃ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE)
      (k : F.obj IE ≅ K) (m : G.obj IE ⟶ Q) (c : Q ≅ M)
      (e : (τ.truncGE (-1)).obj (DerivedCategory.Q.obj L) ≅ (S.obj Q)⟦(1 : ℤ)⟧),
    isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) ∧
    isChartCotangentKernelComparison i k ∧ isChartConormalModuleMap i k m ∧
    isChartModulePullbackMap i i.ker.sheaf IE M rP realization (m ≫ c.hom) ∧
    isCotangentConormalTruncation.{u+1} g.structureMap e ∧
    comparison.hom = (τ.truncGE (-1)).map (@schemeCotangentPresentationIso U P i I loc).inv ≫
      e.hom ≫ (S.map c.hom)⟦(1 : ℤ)⟧'

end HodgeAtoms.Stack
