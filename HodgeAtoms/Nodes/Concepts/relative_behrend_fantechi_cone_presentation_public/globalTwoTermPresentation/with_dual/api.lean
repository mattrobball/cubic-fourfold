module

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import all HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The resolution presents its own class, with the given dual identifications. -/
theorem exists_presentation_withDual {k : Type} [Field k]
    {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
            X.X.toSchPseudofunctor)))) :
    ∃ (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
      (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
      (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual),
      (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre (A := P.zero) (B := P.neg) P.differential).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
            X.X.toSchPseudofunctor))) := by
  exact ⟨globalTwoTermPresentationOfResolution hX hB p E, dualIso₀, dualIso₁, dualIsoEq⟩

end HodgeAtoms.Stack
