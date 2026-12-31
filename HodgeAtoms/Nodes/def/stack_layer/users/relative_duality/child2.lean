module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Restriction of scalars along the structure-sheaf comparison on derived categories

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`structureSheafDerivedModuleEquivalence` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne--Mumford stack `X`, restriction of scalars along the comparison
`structureSheafComparison X` from the underlying sheaf of rings of the commutative structure
sheaf to the structure sheaf `O_X` preserves finite limits and finite colimits, and its derived
functor is the functor of an equivalence between the derived categories of modules; an object
lies in `D_qc(X)` exactly when every cohomology sheaf of its image is quasi-coherent. -/
@[blueprint "def.stack_layer.users.relative_duality.child2"]
theorem structureSheafDerivedModuleEquivalence (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X) :
    let C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
    let B := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI : HasDerivedCategory C := HasDerivedCategory.standard C
    letI : HasDerivedCategory B := HasDerivedCategory.standard B
    let G : C ⥤ B := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom
    ∃ hlim : Limits.PreservesFiniteLimits G, ∃ hcol : Limits.PreservesFiniteColimits G,
      letI : Limits.PreservesFiniteLimits G := hlim
      letI : Limits.PreservesFiniteColimits G := hcol
      ∃ e : DerivedCategory C ≌ DerivedCategory B,
        e.functor = G.mapDerivedCategory ∧
          ∀ E : DerivedCategory C,
            qcDerivedSubcategory X.toSchPseudofunctor E ↔
              ∀ i : ℤ, SheafOfModules.isQuasicoherent
                (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
                ((HomologicalComplexUpToQuasiIso.homologyFunctor
                  (C := B) (c := ComplexShape.up ℤ) i).obj (e.functor.obj E)) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := HasDerivedCategory.standard _
  -- Preservation from sheaf-level equivalence child
  obtain ⟨_, hlim, hcol⟩ := sheafRestrictEquivalence (structureSheafComparison X)
  let sheafEquiv := sheafRestrictEquiv (structureSheafComparison X)
  haveI : sheafEquiv.functor.Additive := inferInstanceAs ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).Additive)
  haveI : Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) := hlim
  haveI : Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) := hcol
  refine ⟨hlim, hcol, ?_⟩
  -- Derived equivalence via mapDerivedCategory
  let derivedEquiv : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ≌
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    sheafEquiv.mapDerivedCategory
  have hDerivedFunctor : derivedEquiv.functor = (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).mapDerivedCategory := by
    have h1 : derivedEquiv.functor = sheafEquiv.functor.mapDerivedCategory := CategoryTheory.Equivalence.mapDerivedCategory_functor sheafEquiv
    have h2 : sheafEquiv.functor.mapDerivedCategory = (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).mapDerivedCategory := rfl
    exact h1.trans h2
  have hHomology (E) (i : ℤ) :
      (DerivedCategory.homologyFunctor _ i).obj (derivedEquiv.functor.obj E) ≅
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj
          ((DerivedCategory.homologyFunctor _ i).obj E) := by
    let comparison := Classical.choose (homology_mapDerivedCategory
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) i)
    rw [hDerivedFunctor]
    exact comparison.app E
  refine ⟨derivedEquiv, hDerivedFunctor, ?_⟩
  · intro E
    constructor
    · intro hE i
      have hQcC : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)) ((DerivedCategory.homologyFunctor _ i).obj E) := hE i
      have hQcB : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj ((DerivedCategory.homologyFunctor _ i).obj E)) :=
        (quasicoherent_restrict_of_isIso X hX).mp hQcC
      have hQc : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ((DerivedCategory.homologyFunctor _ i).obj (derivedEquiv.functor.obj E)) :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso (hHomology E i).symm hQcB
      exact hQc
    · intro hB
      intro i
      have hQcB : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ((DerivedCategory.homologyFunctor _ i).obj (derivedEquiv.functor.obj E)) := hB i
      have hQcG : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj ((DerivedCategory.homologyFunctor _ i).obj E)) :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso (hHomology E i) hQcB
      have hQcC : (SheafOfModules.isQuasicoherent (structureSheaf X.toSchPseudofunctor)) ((DerivedCategory.homologyFunctor _ i).obj E) :=
        (quasicoherent_restrict_of_isIso X hX).mpr hQcG
      exact hQcC

end HodgeAtoms.Stack
