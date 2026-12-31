module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The derived module pullback in the stack model is quasi-coherent. -/
@[blueprint "etale_perfect_pullback_qc"]
theorem etalePerfectPullbackQc
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory) :
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
    letI := derivedSheafLocallySmall (ringCatSheaf RX)
    letI : HasDerivedCategory.{u + 1} AX :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
    let RY := structureSheafCommRing Y.toSchPseudofunctor
    let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
    letI := derivedSheafLocallySmall (ringCatSheaf RY)
    letI : HasDerivedCategory.{u + 1} AY :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
    let eX := etaleDerivedModuleEquivalence X hX
    let eY := etaleDerivedModuleEquivalence Y hY
    let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P.obj.obj))
    qcDerivedSubcategory Y.toSchPseudofunctor E := by
  classical
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  letI := derivedSheafLocallySmall (ringCatSheaf RX)
  letI : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
  letI := derivedSheafLocallySmall (ringCatSheaf RY)
  letI : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let eX := etaleDerivedModuleEquivalence X hX
  let eY := etaleDerivedModuleEquivalence Y hY
  let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P.obj.obj))
  have specX := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (structureSheafDerivedModuleEquivalence X hX)))
  let eXstd := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (structureSheafDerivedModuleEquivalence X hX)))
  have hsrc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf RX)
      (((@DerivedCategory.homologyFunctor AX _ _ (HasDerivedCategory.standard AX) i).obj
        (eXstd.functor.obj P.obj.obj))) :=
    (specX.2 P.obj.obj).1 P.obj.property
  let hsmallX : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let εX := Localization.uniq
    (@DerivedCategory.Q AX _ _ (HasDerivedCategory.standard AX))
    (@DerivedCategory.Q AX _ _ hsmallX)
    (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
  have homIsoX : ∀ i : ℤ, εX.functor ⋙ (@DerivedCategory.homologyFunctor AX _ _ hsmallX i) ≅
      (@DerivedCategory.homologyFunctor AX _ _ (HasDerivedCategory.standard AX) i) := by
    intro i
    have hcomp : (@DerivedCategory.Q AX _ _ (HasDerivedCategory.standard AX)) ⋙
          (εX.functor ⋙ (@DerivedCategory.homologyFunctor AX _ _ hsmallX i)) ≅
        (@DerivedCategory.Q AX _ _ (HasDerivedCategory.standard AX)) ⋙
          (@DerivedCategory.homologyFunctor AX _ _ (HasDerivedCategory.standard AX) i) :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Localization.compUniqFunctor
          (@DerivedCategory.Q AX _ _ (HasDerivedCategory.standard AX))
          (@DerivedCategory.Q AX _ _ hsmallX)
          (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))) _ ≪≫
        (@DerivedCategory.homologyFunctorFactors AX _ _ hsmallX i) ≪≫
        (@DerivedCategory.homologyFunctorFactors AX _ _
          (HasDerivedCategory.standard AX) i).symm
    exact (Localization.fullyFaithfulWhiskeringLeft
      (@DerivedCategory.Q AX _ _ (HasDerivedCategory.standard AX))
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)) AX).preimageIso hcomp
  have hsrcSmall : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf RX)
      (((@DerivedCategory.homologyFunctor AX _ _ hsmallX i).obj
        (eX.functor.obj P.obj.obj))) := by
    intro i
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf RX)).prop_of_iso
      ((homIsoX i).app (eXstd.functor.obj P.obj.obj)).symm (hsrc i)
  let hsmallY : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let εY := Localization.uniq
    (@DerivedCategory.Q AY _ _ (HasDerivedCategory.standard AY))
    (@DerivedCategory.Q AY _ _ hsmallY)
    (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
  have hmid : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf RY)
      (((@DerivedCategory.homologyFunctor AY _ _ hsmallY i).obj
        ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P.obj.obj)))) :=
    stacksTag08F4DerivedPullbackQcoh g hX hY (eX.functor.obj P.obj.obj) hsrcSmall
  have specY := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (structureSheafDerivedModuleEquivalence Y hY)))
  let eYstd := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (structureSheafDerivedModuleEquivalence Y hY)))
  have homIsoY : ∀ i : ℤ, εY.functor ⋙ (@DerivedCategory.homologyFunctor AY _ _ hsmallY i) ≅
      (@DerivedCategory.homologyFunctor AY _ _ (HasDerivedCategory.standard AY) i) := by
    intro i
    have hcomp : (@DerivedCategory.Q AY _ _ (HasDerivedCategory.standard AY)) ⋙
          (εY.functor ⋙ (@DerivedCategory.homologyFunctor AY _ _ hsmallY i)) ≅
        (@DerivedCategory.Q AY _ _ (HasDerivedCategory.standard AY)) ⋙
          (@DerivedCategory.homologyFunctor AY _ _ (HasDerivedCategory.standard AY) i) :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Localization.compUniqFunctor
          (@DerivedCategory.Q AY _ _ (HasDerivedCategory.standard AY))
          (@DerivedCategory.Q AY _ _ hsmallY)
          (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))) _ ≪≫
        (@DerivedCategory.homologyFunctorFactors AY _ _ hsmallY i) ≪≫
        (@DerivedCategory.homologyFunctorFactors AY _ _
          (HasDerivedCategory.standard AY) i).symm
    exact (Localization.fullyFaithfulWhiskeringLeft
      (@DerivedCategory.Q AY _ _ (HasDerivedCategory.standard AY))
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) AY).preimageIso hcomp
  refine (specY.2 E).2 (fun i => ?_)
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf RY)).prop_of_iso
    (((@DerivedCategory.homologyFunctor AY _ _ hsmallY i).mapIso
      (eY.counitIso.app ((dmStackDerivedPullback g hX hY).obj
        (eX.functor.obj P.obj.obj)))).symm.trans
      ((homIsoY i).app (eYstd.functor.obj E))) (hmid i)

end HodgeAtoms.Stack
