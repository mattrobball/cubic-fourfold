module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.ideal_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedMateExt
public section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false


local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "εP" X:arg => etaleZariskiRingedToposMorphism X

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

-- Use the same sheafification instances as chartConormalMate_generators.
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
set_option cleanup.letToHave false
open scoped AlgebraicGeometry
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- The map from a pulled-back conormal module specified on all sections agrees
with any map having the prescribed values on pulled ideal generators. -/
theorem closedChartMate_of_generators
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (w : i' ≫ r = h ≫ i)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    [loc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing U)))]
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack U) (schemeStack P) _
        (SDM U) (SDM P).isAlgebraicStack I loc) ≅ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (hc : isChartConormalEnd i I M model closed) :
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM U')
    ∀ (k y : (modulePullback.{u+1} _ _ gh).obj M ⟶ M'),
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap w ≫ i'.conormalObjIsoPullbackKer.hom
    let mate := (modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv M M' k
    (∀ (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W s))) =
        chartMateSection h mate W (model.hom.app (op W) (ULift.up s))) →
    let mate' := (modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv M M' y
    (∀ (V : P.Opens) (x : Γ(i.ker.sheaf, V)) (x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.app V (Scheme.Modules.Hom.app i.ker.sheafι V x) →
      HEq (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x')))
        (chartMateSection h mate' (i ⁻¹ᵁ V)
          (model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x))))) →
    k = y := by
  intro gh k y f mate hs mate' hg
  have hy := chartConormalMate_of_generators w model model' mate' hg
  exact ((modulePullbackDirectImageAdjunction.{u+1} _ _ gh).homEquiv M M').injective
    (closedChartMate_ext i h I M M' model closed hc mate mate' fun W s =>
      (hs W s).symm.trans (hy W s))

end HodgeAtoms.Stack.CotangentLocal
