module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coefficient_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.chartCongruences
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] inducedEtaleRingedToposMorphism SchemeEtaleZariski.etaleZariskiRingedToposMorphism
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Transport using the ordinary sheafification instance, comparing adjunctions before
specializing to the kernel sheaves. -/
theorem traceKernel_mate_standard {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules) (L : U.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (C : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P A)
    (t : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj L.val ≅ schemeEtaleZariskiModulePresheaf U C)
    (f : (Scheme.Modules.pullback i).obj N ⟶ L) [IsIso f] :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    ∀ (d : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ C),
    (∀ (W : P.Opens) (x : Γ(N,W)),
      t.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (f.app _ (i.pullbackSections N W x))) =
        chartMateSection i ((Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv A C d)
          W (r.hom.app (op W) (ULift.up x))) →
    ∀ (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (s : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B)
    (m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B) [IsIso m],
    isChartModulePullbackMap i N A B r s m →
    ∀ (V : U.Opens) (y : Γ((Scheme.Modules.pullback i).obj N,V)),
      cast (etaleZariskiDirectImage_obj_eq_top U C V)
        (t.hom.app (op V) (ULift.up (f.app V y))) =
      ((inv m ≫ d).val.app (op (OpenAt U V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U B V) (s.hom.app (op V) (ULift.up y))) := by
  refine fun d hf B s m hm hpb => ?_
  refine traceKernel_chart_inverse_transport i N L A C r t f d ?_ B s m hpb
  intro W x
  refine (hf W x).trans ?_
  refine congrArg (fun a => chartMateSection i a W (r.hom.app (op W) (ULift.up x))) ?_
  apply eq_of_heq
  refine ChartCongruences.homEquiv_heq i A C _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  exact HEq.rfl

/-- Under flat cartesian base change the square-zero map with prescribed conormal mate sends
each section in the pullback model to the image under the conormal map. -/
theorem traceKernel_chart_transport_standard
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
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
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hUdm hU'dm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let Q' := cotangentKernelInQuotientRing.{u + 1} gi'.structureMap
    ∀ (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' Q'),
    let d := squareZeroEtaleCoefficientMap hi hi' sq.w.symm
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap sq.w ≫ i'.conormalObjIsoPullbackKer.hom
    (∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W x))) =
        chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _ gh).homEquiv Q Q' d)
          W (model.hom.app (op W) (ULift.up x))) →
    ∀ (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))
      (s : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj
        ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf)).val ≅
          schemeEtaleZariskiModulePresheaf U' B)
      (n : (Sheaf.modulePullback.{u+1} _ _ gh).obj Q ⟶ B) [IsIso n],
      isChartModulePullbackMap h _ Q B model s n →
      ∀ (V : U'.Opens) (y : Γ((Scheme.Modules.pullback h).obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf),V)),
      cast (etaleZariskiDirectImage_obj_eq_top U' Q' V)
        (model'.hom.app (op V) (ULift.up (f.app V y))) =
      ((inv n ≫ d).val.app (op (OpenAt U' V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U' B V) (s.hom.app (op V) (ULift.up y))) := by
  refine fun model model' => ?_
  have := traceKernel_conormal_flat_iso sq
  with_reducible_and_instances
    exact traceKernel_mate_standard h _ _ _ _ model model'
      ((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
        conormalSquareMap sq.w ≫ i'.conormalObjIsoPullbackKer.hom)
      (squareZeroEtaleCoefficientMap hi hi' sq.w.symm)

/-- Under flat cartesian base change the square-zero coefficient map sends
each section in the pullback model to the image under the conormal map. -/
theorem traceKernel_chart_coefficient_value
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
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
    let Q' := cotangentKernelInQuotientRing.{u + 1} gi'.structureMap
    ∀ (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' Q'),
    traceKernel_chart_conormal_model i model →
    traceKernel_chart_conormal_model i' model' →
    let d := squareZeroEtaleCoefficientMap hi hi' sq.w.symm
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap sq.w ≫ i'.conormalObjIsoPullbackKer.hom
    ∀ (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U')))
      (s : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj
        ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf)).val ≅
          schemeEtaleZariskiModulePresheaf U' B)
      (n : (Sheaf.modulePullback.{u+1} _ _ gh).obj Q ⟶ B) [IsIso n],
      isChartModulePullbackMap h _ Q B model s n →
      ∀ (V : U'.Opens) (y : Γ((Scheme.Modules.pullback h).obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf),V)),
      cast (etaleZariskiDirectImage_obj_eq_top U' Q' V)
        (model'.hom.app (op V) (ULift.up (f.app V y))) =
      ((inv n ≫ d).val.app (op (OpenAt U' V))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U' B V) (s.hom.app (op V) (ULift.up y))) := by
  refine fun model model' h₁ h₂ => ?_
  exact traceKernel_chart_transport_standard sq hi hi' model model'
    (traceKernel_chart_mate_formula sq.w hi hi' model model' h₁ h₂)

end HodgeAtoms.Stack
