module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsAlgebraicStack Y}

/-- The two-term resolution in a perfect obstruction theory has quasi-coherent cohomology. -/
theorem isDmSmallQcoh_resolution (E : RelativePerfectObstructionTheory f hX hY) :
    IsDmSmallQcoh hX (DerivedCategory.Q.obj E.resolution) := by
  have hm := isQuasicoherent_of_isFiniteLocallyFree_dm (X := X) _ E.finiteLocallyFreeMinusOne
  have hz := isQuasicoherent_of_isFiniteLocallyFree_dm (X := X) _ E.finiteLocallyFreeZero
  let := E.boundedBelow
  let := E.boundedAbove
  refine (isDmSmallQcoh_iff hX _).mpr fun i => isQuasicoherent_of_iso hX
    (isQuasicoherent_homology hX E.resolution ?_ i)
    ((DerivedCategory.homologyFunctorFactors _ i).app E.resolution).symm
  intro n
  by_cases hn : n = -1
  · subst n
    exact hm
  by_cases hn' : n = 0
  · subst n
    exact hz
  refine isQuasicoherent_of_isZero hX hz ?_
  rcases lt_or_gt_of_ne hn' with h | h
  · exact E.resolution.isZero_of_isStrictlyGE (-1) n (by omega)
  · exact E.resolution.isZero_of_isStrictlyLE 0 n h

/-- The truncated relative cotangent target has quasi-coherent cohomology. -/
theorem isDmSmallQcoh_truncatedCotangent (hX : IsDeligneMumford X) (hY : IsAlgebraicStack Y)
    (C : RelativeDmCotangentPresentation f) (n : ℤ) :
    IsDmSmallQcoh hX ((DerivedCategory.TStructure.t.truncGE n).obj (C.cotangentObject hX hY)) := by
  refine (isDmSmallQcoh_iff hX _).mpr fun i => ?_
  have h := relativeDmCotangent_cohomology_isQuasicoherent C hX hY i
  rcases lt_or_ge i n with hi | hi
  · exact isQuasicoherent_of_isZero hX h (DerivedCategory.isZero_of_isGE _ n i hi)
  · have H := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app (C.cotangentObject hX hY) hi
    exact isQuasicoherent_of_iso hX h (@asIso _ _ _ _ _ H)

end HodgeAtoms
