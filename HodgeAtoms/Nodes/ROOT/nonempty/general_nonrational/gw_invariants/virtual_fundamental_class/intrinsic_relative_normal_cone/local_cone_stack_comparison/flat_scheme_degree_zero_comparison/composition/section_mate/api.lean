module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

section Sections

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The mate written out in the degree-zero map condition is `degreeZeroMate`. -/
private theorem conditionMate_eq {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (μ : ((dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj K ⟶ L)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))] :
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).homEquiv _ _
      ((((H₀).mapIso ((dmStackDerivedPullback (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).mapIso
            ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K))).symm ≪≫
        ((Sheaf.ringedToposTotalLeftPullback_structures _ _ (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).2.2.choose_spec
          ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K) 0).choose ≪≫
        (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).mapIso
          (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app
              ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K)).symm ≪≫
            (H₀).mapIso ((DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K))).inv ≫
        (H₀).map μ) = degreeZeroMate r K L μ := by
  unfold degreeZeroMate leftPullbackMate leftPullbackHomologyIso
  with_reducible congr 4
  delta HodgeAtoms.dmStackDerivedPullback
  with_reducible rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The mate as written with local definitions in the degree-zero map condition is
`degreeZeroMate`. -/
theorem conditionMate_let_eq {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y) (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))] :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
    let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
    let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
    let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
      ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
    adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ) = degreeZeroMate r K L μ := by
  intro hX hY η F D C k h θ adj
  with_reducible exact conditionMate_eq r K L μ

end Sections

end HodgeAtoms.Stack
