module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Along a flat map of schemes there is a degree-zero map of module models, and it satisfies the
section equation of the degree-zero comparison. -/
theorem exists_isFlatDegreeZeroMap_sections {X Y : Scheme.{u}} (r : Y ⟶ X) (hr : Flat r)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [locY : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r) (DM X) (DM Y)).obj K ⟶ L)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))] :
    ∃ φ : (Scheme.Modules.pullback r).obj A ⟶ B,
      IsFlatDegreeZeroMap r hr K L A B a b μ φ ∧
      ∀ (U : X.Opens) (x : A.val.obj (op U)),
        ULift.up.{u + 1}
            (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ φ).app U x) =
          b.inv.app (op ((Opens.map r.base).obj U))
            (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x))) :=
  ⟨((@flatSchemeDegreeZeroComparison X Y r hr locX locY K L A B a b).choose_spec.choose_spec
    μ).exists.choose, ⟨rfl⟩, chosen_sections r K L A B a b μ⟩

end HodgeAtoms.Stack
