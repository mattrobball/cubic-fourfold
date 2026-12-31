module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

section Sections

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The map into the direct image that the degree-zero condition compares with the sections. -/
noncomputable def degreeZeroMate {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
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
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))))]
    :
    (H₀).obj K ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj ((H₀).obj L) :=
  leftPullbackMate (SmallRing X) (SmallRing Y)
    (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L μ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- `degreeZeroMate` is the mate of the derived map along the induced morphism of étale ringed
topoi. -/
theorem degreeZeroMate_def {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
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
    degreeZeroMate r K L μ =
  leftPullbackMate (SmallRing X) (SmallRing Y)
    (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))) K L μ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The action of a map into a direct image on Zariski sections. -/
noncomputable def mateSection {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    {P : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj Q) (U : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op U)) :
    (schemeEtaleZariskiModulePresheaf Y Q).obj (op ((Opens.map r.base).obj U)) :=
  ((schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.inv.app
      ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q)).hom.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U))
    (((ε X).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app
      (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) x)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The value of `mateSection` on a section. -/
theorem mateSection_def {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    {P : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj Q) (U : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op U)) :
    mateSection r m U x =
  ((schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta.inv.app
      ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Q)).hom.app (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U))
    (((ε X).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).map m)).hom.app
      (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj U)) x) := by
  rfl

end Sections

end HodgeAtoms.Stack
