module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.topology
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_change_topology

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- For a quasi-compact quasi-separated morphism of schemes, the comparison of the Zariski and the
étale derived direct image is invertible at a complex with quasi-coherent cohomology. -/
theorem isIso_derivedDirectImageComparison_app_of_isQuasicoherent {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f]
    (A : DerivedCategory
      (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))
    (hA : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((DerivedCategory.homologyFunctor _ i).obj A)) :
    IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A) := by
  have hX : IsDeligneMumford (schemeStack X) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
  have hS : IsDeligneMumford (schemeStack S) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
  exact isIso_mateEquiv_app_of_unit_of_counit
    (derivedPullbackDirectImageAdjunction _ _
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism S)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ (etaleZariskiRingedToposMorphism X)).derivedAdj
    (TwoSquare.mk _ _ _ _ (schemeEtaleZariskiDerivedPullbackComparison f).inv) inferInstance A
    (isIso_changeTopology_unit_app_of_isQuasicoherent X A hA)
    (isIso_changeTopology_counit_app_of_isQuasicoherent S _
      (etaleDirectImage_homology_isQuasicoherent f hS hX _
        (schemeEtaleZariskiQcChangeTopology X A hA)))

end HodgeAtoms.SchemeEtaleZariski
