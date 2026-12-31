module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_unique

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- **The fixed vertex carries the obstruction theory of the fixed locus.** Let `F` be a
relative perfect obstruction theory on a Deligne-Mumford stack, `N` a complex with an
operator `d`, and `J`, `R` two character retracts of `N` for `d`, the second one with summand
the complex of `F`. Let `φ` be a map from `N` to a complex `B`, and `κ` an isomorphism from
the cotangent object of `F` to `B` such that the map of `F` followed by `κ` is the inclusion
of `R` followed by `φ`. Then the summand of `J` is isomorphic to the complex of `F`, and the
inclusion of `J` followed by `φ` is an isomorphism on cohomology in degree `0` and an
epimorphism on cohomology in degree `-1`. -/
theorem bigJFixed_fixed_theory_vertex {X Y : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X Y} {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}
    (F : RelativePerfectObstructionTheory f hX hY)
    {A N B : DerivedCategory (DifferentialStackModules X)} {d : N ⟶ N}
    {J : Retract A N} {R : Retract (DerivedCategory.Q.obj F.resolution) N}
    (hJ : bigJFixed_spectral_retract d J) (hR : bigJFixed_spectral_retract d R)
    (φ : N ⟶ B) (κ : F.presentation.cotangentObject hX hY ≅ B)
    (hF : F.morphism ≫ κ.hom = R.i ≫ φ) :
    ∃ eA : A ≅ DerivedCategory.Q.obj F.resolution,
      eA.hom = J.i ≫ R.r ∧ J.i ≫ φ = eA.hom ≫ F.morphism ≫ κ.hom ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map (J.i ≫ φ)) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map (J.i ≫ φ)) := by
  obtain ⟨e, he, -, hφ⟩ := bigJFixed_spectral_vertex hJ hR φ
  have h : J.i ≫ φ = e.hom ≫ F.morphism ≫ κ.hom := by rw [hF]; exact hφ
  have := F.isoH0
  have := F.epiHMinus1
  refine ⟨e, he, h, ?_, ?_⟩
  · rw [h, Functor.map_comp, Functor.map_comp]
    infer_instance
  · rw [h, Functor.map_comp, Functor.map_comp]
    exact epi_comp _ _

end HodgeAtoms.Stack
