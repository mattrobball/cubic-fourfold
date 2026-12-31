module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem coneSpecialization_classValue {F X : StackInGroupoids.{0}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (w : (cotangentKernelInSourceRing.{1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)) :
    let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
    cotangentKernelSectionValue φ w = dmConormalKernelInclusion i hX hF V w ∧
    (eqToHom (dmConormalModule_def i hX hF)).val.app (op V) (dmConormalClass i hX hF V w) =
      cotangentKernelSectionClass φ w := by
  exact ⟨(dmConormalKernelInclusion_def i hX hF V w).symm, dmConormalClass_def i hX hF V w⟩
end HodgeAtoms.Stack
