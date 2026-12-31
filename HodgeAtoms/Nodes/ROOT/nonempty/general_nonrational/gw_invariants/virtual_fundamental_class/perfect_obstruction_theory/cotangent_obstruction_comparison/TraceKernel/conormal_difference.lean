module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient_value
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

/-- A section of the pulled ideal whose coefficient is the difference of two lifts
maps to the conormal class of the ideal section representing that difference. -/
theorem traceKernel_conormal_difference
    {Y U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r] (sq : IsPullback i' h r i)
    (hi : IsSquareZeroThickening i) (hi' : IsSquareZeroThickening i')
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))] :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU'dm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let gi' := inducedEtaleRingedToposMorphism (schemeStackMap i') hP'dm hU'dm
    let _gr := inducedEtaleRingedToposMorphism (schemeStackMap r) hPdm hP'dm
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hUdm hU'dm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    ∀ (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q),
    traceKernel_chart_conormal_model i model →
    let d := squareZeroEtaleCoefficientMap hi hi' sq.w.symm
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap sq.w ≫ i'.conormalObjIsoPullbackKer.hom
    ∀ (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))
      (s : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj
        ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf)).val ≅
          schemeEtaleZariskiModulePresheaf U' B)
      (n : (Sheaf.modulePullback.{u+1} _ _ gh).obj Q ⟶ B) [IsIso n],
      isChartModulePullbackMap h _ Q B model s n →
      ∀ (y : Γ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf),⊤)),
      ∀ (g l : P' ⟶ Y) (W : Y.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ W) (hl : ⊤ ≤ l ⁻¹ᵁ W)
        (x : Γ(Y,W)) (z : Γ(i'.ker.sheaf,⊤)),
      l.appLE W ⊤ hl x = g.appLE W ⊤ hg x + (show Γ(P',⊤) from i'.ker.sheafι.app ⊤ z) →
      let j := (exists_chartPullbackPoint i' ⊤).choose
      let inclusion := (cotangentSquareZeroKernel_existsUnique gi'.structureMap
        (squareZeroEtaleQuotient i' hi').1 (squareZeroEtaleQuotient i' hi').2).exists.choose
    let G := inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM P')
    let K := inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM Y) (SDM P')
    let b := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
      (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
    let v := ((inv n ≫ d).val.app (op (OpenAt U' ⊤))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U' B ⊤) (s.hom.app (op ⊤) (ULift.up y)))
    (∀ (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P' ⊤)))
      (r : (K.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P' ⊤))),
      (inclusion.val.app (op (OpenAt U' ⊤))).hom v =
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) j
          (cotangentPulledBackRingSections K.geometric K.structureMap r b) -
        cotangentPulledBackRingSections gi'.geometric (𝟙 _) j
          (cotangentPulledBackRingSections G.geometric G.structureMap p b)) →
    i'.pullbackSections i'.ker.sheaf ⊤ z = f.app ⊤ y := by
  refine fun model hmodel B s n hn hpb y g l W hg hl x z hz hv => ?_
  obtain ⟨m',hm'⟩ := traceKernel_conormal_model_exists i' hi'
  have hc := traceKernel_chart_coefficient_value sq hi hi' model m' hmodel hm' B s n hpb ⊤ y
  have hv' := traceKernel_conormal_value_eq i' hi' m' hm' g l W hg hl x z hz _ hv
  exact traceKernel_chart_section_inj _ _ m' ⊤ (hv'.trans hc.symm)

end HodgeAtoms.Stack
