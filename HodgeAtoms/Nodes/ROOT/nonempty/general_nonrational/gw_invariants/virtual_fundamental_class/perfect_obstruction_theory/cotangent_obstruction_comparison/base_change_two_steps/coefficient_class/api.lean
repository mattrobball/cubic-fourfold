module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap

/-- Pulling back a kernel representative computes the coefficient map on its class. -/
theorem squareZeroEtaleCoefficientMap_class
    {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    let φi := EtaleStructureMap i
    let φj := EtaleStructureMap j
    let Ji := cotangentKernelInQuotientRing.{u + 1} φi
    let sq := CategoryTheory.Sheaf.RingedToposMorphism.squareBaseRingMap
      (schemeMapToEtaleRingedTopos i) (schemeMapToEtaleRingedTopos j)
      (schemeMapToEtaleRingedTopos b) (schemeMapToEtaleRingedTopos a)
      (squareZeroSchemeEtaleSquare_exists w).choose
    let c := squareZeroEtaleCoefficientMap hi hj w
    ∀ (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (p : ((schemeMapToEtaleRingedTopos a).geometric.L.obj
            ((presheafToSheaf (etaleTopology (schemeStack T).toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
      (s : (cotangentKernelInSourceRing.{u+1} φi).val.obj (op V))
      (t : (cotangentKernelInSourceRing.{u+1} φj).val.obj (op W)),
      cotangentKernelSectionValue φj t =
        cotangentPulledBackRingSections (schemeMapToEtaleRingedTopos a).geometric sq.1 p
          (cotangentKernelSectionValue φi s) →
      (c.val.app (op W)).hom (modulePullbackPointValue (schemeMapToEtaleRingedTopos a)
        Ji p (cotangentKernelSectionClass φi s)) = cotangentKernelSectionClass φj t := by
  intro φi φj Ji sq c V W p s t h
  have hi' := (cotangentSquareZeroKernel_existsUnique φi
    (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose_spec
  have hj' := (cotangentSquareZeroKernel_existsUnique φj
    (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose_spec
  apply hj'.2.1 W
  refine (squareZeroEtaleCoefficientMap_sections hi hj w V W p
    (cotangentKernelSectionClass φi s)).trans ?_
  exact (congrArg (cotangentPulledBackRingSections
    (schemeMapToEtaleRingedTopos a).geometric sq.1 p) (hi'.1 V s)).trans
      (h.symm.trans (hj'.1 W t).symm)

end HodgeAtoms.Stack
