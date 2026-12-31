module

public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- A chain map of two-term presentations over the same derived target whose dual in negative degree is the specified map of bundles. -/
structure BigJFixedTermInclusion {X : StackInGroupoids.{0}}
    {A B C D : DifferentialStackModules X} {Z : DerivedCategory (DifferentialStackModules X)}
    (d : A ⟶ B) (d' : C ⟶ D)
    (ψ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)) ⟶ Z)
    (ψ₀ : Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d' (by decide)) ⟶ Z)
    {N M : StackFiniteLocallyFreeModule X} (π : M.carrier ⟶ N.carrier)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ A.dual)
    (e₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ C.dual) where
  neg : A ⟶ C
  zero : B ⟶ D
  comm : neg ≫ d' = d ≫ zero
  arrow : Q.map (HomologicalComplex.doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
    (by decide) neg zero comm) ≫ ψ₀ = ψ
  dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
      (stackFiniteLocallyFree_toEtaleMap π) ≫ e.hom =
    e₀.hom ≫ (MonoidalClosed.pre neg).app (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))

end HodgeAtoms
