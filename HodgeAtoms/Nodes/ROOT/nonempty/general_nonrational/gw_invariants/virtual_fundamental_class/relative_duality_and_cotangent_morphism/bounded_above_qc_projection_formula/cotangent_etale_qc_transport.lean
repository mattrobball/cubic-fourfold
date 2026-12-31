module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Quasi-coherence of a relative cotangent presentation is preserved when it is
viewed through the étale derived-module equivalence. -/
@[blueprint "cotangent_etale_qc_transport"]
theorem relativeDmCotangentEtaleDerivedQcoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI : LocallySmall.{u + 1} _ := derivedSheafLocallySmall (ringCatSheaf R)
    let small : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
    letI : HasDerivedCategory.{u + 1} A := small
    let C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
    letI : HasDerivedCategory C := HasDerivedCategory.standard C
    qcDerivedSubcategory X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence X hX).inverse.obj
        (P.cotangentObject hX hS)) := by
  intro R A hsmall C
  letI : HasDerivedCategory.{u + 1} A := hsmall
  -- Quasi-coherence of the cotangent complex's cohomology on the ring-sheaf side,
  -- in the small derived category.
  have hK : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf R)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (C := A) (ComplexShape.up ℤ) i).obj
        (P.cotangentObject hX hS)) :=
    fun i => relativeDmCotangent_cohomology_isQuasicoherent P hX hS i
  -- The inverse of the étale equivalence: first change localization, then change rings.
  have hinv : (etaleDerivedModuleEquivalence X hX).inverse =
      (Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor ⋙
      (Classical.choose (Classical.choose_spec (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX)))).inverse :=
    etaleDerivedModuleEquivalence_inverse X hX
  rw [hinv, Functor.comp_obj]
  -- The quasi-coherence criterion for the structure-sheaf comparison equivalence.
  obtain ⟨-, hiff⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (structureSheafDerivedModuleEquivalence X hX)))
  refine (hiff _).mpr ?_
  intro i
  -- Transport along the counit of the structure-sheaf equivalence.
  refine (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
    ((@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).mapIso
      ((Classical.choose (Classical.choose_spec (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX)))).counitIso.app _)).symm ?_
  -- Homology commutes with the change-of-localization functor: check on a
  -- representative complex via `homologyFunctorFactors` on both sides.
  haveI : (@DerivedCategory.Q A _ _ hsmall).EssSurj :=
    CategoryTheory.Localization.essSurj _
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  let K0 := (@DerivedCategory.Q A _ _ hsmall).objPreimage (P.cotangentObject hX hS)
  have hK0 : (@DerivedCategory.Q A _ _ hsmall).obj K0 ≅ P.cotangentObject hX hS :=
    (@DerivedCategory.Q A _ _ hsmall).objObjPreimageIso _
  have iso1 : (@DerivedCategory.homologyFunctor A _ _ hsmall i).obj
        (P.cotangentObject hX hS) ≅
      (@DerivedCategory.homologyFunctor A _ _ hsmall i).obj
        ((@DerivedCategory.Q A _ _ hsmall).obj K0) :=
    (@DerivedCategory.homologyFunctor A _ _ hsmall i).mapIso hK0.symm
  have iso2 : (@DerivedCategory.homologyFunctor A _ _ hsmall i).obj
        ((@DerivedCategory.Q A _ _ hsmall).obj K0) ≅
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).obj K0 :=
    (@DerivedCategory.homologyFunctorFactors A _ _ hsmall i).app K0
  have iso3 : (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).obj K0 ≅
      (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
        ((@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)).obj K0) :=
    (@DerivedCategory.homologyFunctorFactors A _ _ (HasDerivedCategory.standard A) i).symm.app K0
  have iso4 : (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
        ((@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)).obj K0) ≅
      (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
        ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
          (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
          (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.obj
          ((@DerivedCategory.Q A _ _ hsmall).obj K0)) :=
    (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).mapIso
      ((CategoryTheory.Localization.compUniqFunctor _ _ _).app K0).symm
  have iso5 : (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
        ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
          (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
          (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.obj
          ((@DerivedCategory.Q A _ _ hsmall).obj K0)) ≅
      (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).obj
        ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
          (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
          (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.obj
          (P.cotangentObject hX hS)) :=
    (@DerivedCategory.homologyFunctor A _ _ (HasDerivedCategory.standard A) i).mapIso
      ((Localization.uniq (@DerivedCategory.Q A _ _ hsmall)
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor.mapIso hK0)
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
    (iso1.trans (iso2.trans (iso3.trans (iso4.trans iso5)))) (hK i)

end HodgeAtoms.Stack
