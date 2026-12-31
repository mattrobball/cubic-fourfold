module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Naturality of the étale pullback comparison, transported across an equality of
functors: if `G` is the ringed-topos module pullback along `g`, the naturality square
commutes with the comparison transported along the equality. -/
theorem stackFiniteLocallyFree_etalePullbackComparison_naturality_of_eq
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (G : DifferentialStackModules X ⥤ DifferentialStackModules X')
    (h : G = Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hX'))
    {M₀ M₁ : StackFiniteLocallyFreeModule X} (δ : M₀.carrier ⟶ M₁.carrier) :
    G.map ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ)) ≫
      Eq.mpr (congrArg (fun H : DifferentialStackModules X ⥤ DifferentialStackModules X' =>
          H.obj ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale M₁)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁))) h)
        (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₁) =
      Eq.mpr (congrArg (fun H : DifferentialStackModules X ⥤ DifferentialStackModules X' =>
          H.obj ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
            (stackFiniteLocallyFree_toEtale M₀)) ⟶
          (SheafOfModules.restrictScalars (structureSheafComparison X').hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀))) h)
        (stackFiniteLocallyFree_etalePullbackComparison g hX hX' M₀) ≫
          (SheafOfModules.restrictScalars (structureSheafComparison X').hom).map
            (stackFiniteLocallyFree_toEtaleMap
              (stackFiniteLocallyFree_pullbackMap g δ)) := by
  subst h
  simpa using stackFiniteLocallyFree_etalePullbackComparison_naturality g hX hX' δ

end HodgeAtoms.Stack
