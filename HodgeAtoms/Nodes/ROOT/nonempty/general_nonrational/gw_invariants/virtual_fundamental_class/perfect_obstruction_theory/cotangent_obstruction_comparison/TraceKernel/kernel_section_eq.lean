module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_kernel_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ring_difference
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

/-- A conormal section with kernel value the difference of two lifted
functions is the class of the ideal section representing that difference. -/
theorem traceKernel_kernel_section_eq {Y U P : Scheme.{u}} (i : U ⟶ P)
    (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let gi₀ := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let Q₀ := cotangentKernelInQuotientRing.{u + 1} gi₀.structureMap
    let A₀ := (Sheaf.ringedInverseImage gi₀.geometric).obj (EtaleRing P)
    let inverseImage₀ : Sheaf.RingedToposMorphism (EtaleRing P) A₀ := ⟨gi₀.geometric, 𝟙 A₀⟩
    let F₀ := Sheaf.modulePullback.{u+1} _ _ inverseImage₀
    let G₀ := Sheaf.modulePullback.{u+1} _ _ gi₀
    let IE₀ := (normalChartEtaleModule P).obj i.ker.sheaf
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE₀)
      (k : F₀.obj IE₀ ≅ cotangentKernelInSourceRing.{u+1} gi₀.structureMap)
      (m : G₀.obj IE₀ ⟶ Q₀),
      isChartEtaleModuleComparison P i.ker.sheaf IE₀ rP (𝟙 _) →
      isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
      ∀ (model : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U Q₀),
      isChartModulePullbackMap i i.ker.sheaf IE₀ Q₀ rP model m →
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
  intro hP hU gi₀ Q₀ A₀ inverseImage₀ F₀ G₀ IE₀ rP k m hE hk hm model hpb
    g l W hg hl x s hs j inclusion G K b v hv
  obtain ⟨p,r,hpr⟩ := traceKernel_chart_ring_difference g l W hg hl x _ hs
  apply (cotangentSquareZeroKernel_existsUnique gi₀.structureMap
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose_spec.2.1 (OpenAt U ⊤)
  refine (traceKernel_chart_kernel_value i hi rP k m hE hk hm model hpb ⊤ s).trans ?_
  refine Eq.trans ?_ (hv p r).symm
  rw [← map_sub]
  exact congrArg (cotangentPulledBackRingSections gi₀.geometric (𝟙 _) j) hpr.symm

end HodgeAtoms.Stack
