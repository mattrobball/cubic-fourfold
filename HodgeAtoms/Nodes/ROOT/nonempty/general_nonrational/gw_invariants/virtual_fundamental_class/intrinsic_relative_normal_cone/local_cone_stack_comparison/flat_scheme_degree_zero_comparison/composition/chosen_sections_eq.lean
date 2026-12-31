module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Module pullback along the morphism of small étale ringed topoi induced by a flat map of schemes
is exact. -/
theorem flat_schemeModulePullback_exact {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r] :
    PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y))) ∧
    PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y))) :=
  (Sheaf.modulePullback_preserves_flat (SmallRing X) (SmallRing Y)
    (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y))).2
    (representableFlat_induces_ringedToposFlat (schemeStackMap r) (DM X) (DM Y)
      (schemeStackMap_representableFlat r))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A map which is equal to the one chosen by the flat scheme degree-zero comparison satisfies the
section equation of that comparison. -/
theorem sections_of_eq_chosen {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r) (DM X) (DM Y)).obj K ⟶ L)
    (e : (Scheme.Modules.pullback r).obj A ⟶ B)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    (he : e = ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose)
    (U : X.Opens) (x : A.val.obj (op U)) :
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x))) := by
  subst he
  exact chosen_sections r K L A B a b μ U x

end HodgeAtoms.Stack
