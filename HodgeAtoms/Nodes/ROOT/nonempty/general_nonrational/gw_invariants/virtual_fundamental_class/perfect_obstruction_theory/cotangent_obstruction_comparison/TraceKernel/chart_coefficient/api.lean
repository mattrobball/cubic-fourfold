module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_section_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_model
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

/-- A square-zero thickening has a compatible conormal model. -/
theorem traceKernel_conormal_model_exists {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    ∃ model, traceKernel_chart_conormal_model i model := by
  obtain ⟨model,θ,rP,k,m,_,hE,hk,hm,hp⟩ := exists_conormalModel i hi
  exact ⟨model,rP,k,m,hE,hk,hm,hp⟩

/-- A conormal section with kernel value the difference of two lifted
functions is the class of the ideal section representing that difference. -/
theorem traceKernel_conormal_value_eq {Y U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i] (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi₀ := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let Q₀ := cotangentKernelInQuotientRing.{u + 1} gi₀.structureMap
      ∀ (model : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U Q₀),
      traceKernel_chart_conormal_model i model →
      ∀ (g l : P ⟶ Y) (W : Y.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ W) (hl : ⊤ ≤ l ⁻¹ᵁ W)
        (x : Γ(Y,W)) (s : Γ(i.ker.sheaf,⊤)),
      l.appLE W ⊤ hl x = g.appLE W ⊤ hg x + (show Γ(P,⊤) from i.ker.sheafι.app ⊤ s) →
      let j := (exists_chartPullbackPoint i ⊤).choose
      let inclusion := (cotangentSquareZeroKernel_existsUnique gi₀.structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    let G := inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM P)
    let K := inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM Y) (SDM P)
    let b := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
      (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
    ∀ v : Q₀.val.obj (op (OpenAt U ⊤)),
    (∀ (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P ⊤)))
      (r : (K.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P ⊤))),
      (inclusion.val.app (op (OpenAt U ⊤))).hom v =
        cotangentPulledBackRingSections gi₀.geometric (𝟙 _) j
          (cotangentPulledBackRingSections K.geometric K.structureMap r b) -
        cotangentPulledBackRingSections gi₀.geometric (𝟙 _) j
          (cotangentPulledBackRingSections G.geometric G.structureMap p b)) →
    cast (etaleZariskiDirectImage_obj_eq_top U Q₀ ⊤)
      (model.hom.app (op ⊤) (ULift.up (i.pullbackSections i.ker.sheaf ⊤ s))) = v := by
  refine fun model hmodel => ?_
  obtain ⟨rP,k,m,hE,hk,hm,hp⟩ := hmodel
  exact traceKernel_kernel_section_eq i hi rP k m hE hk hm model hp

/-- Package the comparisons in an ideal realization as a compatible conormal model. -/
theorem traceKernel_chart_conormal_intro {U P : Scheme.{u}} (i : U ⟶ P)
    [IsClosedImmersion i]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    let hPdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hUdm := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi := inducedEtaleRingedToposMorphism (schemeStackMap i) hPdm hUdm
    let Q := cotangentKernelInQuotientRing.{u + 1} gi.structureMap
    let A := (Sheaf.ringedInverseImage gi.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨gi.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u+1} _ _ gi
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    ∀ (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Q)
      (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
            schemeEtaleZariskiModulePresheaf P IE)
          (k : F.obj IE ≅ cotangentKernelInSourceRing.{u+1} gi.structureMap) (m : G.obj IE ⟶ Q),
        isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) →
        isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
        isChartModulePullbackMap i i.ker.sheaf IE Q rP model m →
      traceKernel_chart_conormal_model i model :=
  fun _ rP k m he hk hm hp => ⟨rP,k,m,he,hk,hm,hp⟩

end HodgeAtoms.Stack
