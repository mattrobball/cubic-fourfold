module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- If the comparison of relative cotangent complexes over a 2-commutative square is invertible in
degree zero and surjective in degree minus one, there is a compatible globally presented
obstruction theory, with a given cotangent presentation, whose resolution is the termwise pullback
of the resolution of the given theory; it has the same ranks. -/
theorem RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise_of_comparison
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (P' : RelativeDmCotangentPresentation p')
    (comparisonZero : IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) 0).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val))
    (comparisonMinusOne : Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X'.toSchPseudofunctor))) (-1)).map
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val)) :
    ∃ E' : RelativePerfectObstructionTheory p' hX' hB',
      E'.presentation = P' ∧ E.IsBaseChangeCompatible E' g i e ∧
      (∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → E'.HasRanks r₁ r₀) ∧
      (let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
      letI : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (inducedEtaleRingedToposMorphism g hX hX')).choose
      Nonempty ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅
        E'.resolution)) := by
  obtain ⟨R', hGE, hLE, hfl₁, hfl₀, eTerm, comparison, -, hranks⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution_termwise (hX' := hX') E g
  obtain ⟨hE₀, hE₁⟩ := HodgeAtoms.dmStackDerivedPullback_homology_iso_epi g hX hX' E.morphism
    (by
      haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      haveI : E.resolution.IsLE 0 := inferInstance
      infer_instance)
    (relativeDmCotangent_isLE E.presentation hX hB) E.isoH0 E.epiHMinus1
  refine ⟨{ presentation := P'
            resolution := R'
            boundedBelow := hGE
            boundedAbove := hLE
            finiteLocallyFreeMinusOne := hfl₁
            finiteLocallyFreeZero := hfl₀
            morphism := comparison.inv ≫
              ((dmStackDerivedPullback g hX hX').map E.morphism ≫
                (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e
                  E.presentation P').val)
            isoH0 := ?_
            epiHMinus1 := ?_ }, rfl, ?_, ?_, ⟨eTerm⟩⟩
  · haveI := hE₀
    haveI := comparisonZero
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · haveI := hE₁
    haveI := comparisonMinusOne
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · refine ⟨comparison, ?_⟩
    rw [Iso.hom_inv_id_assoc]
  · intro r₁ r₀ hr
    exact hranks r₁ r₀ hr

/-- On a 2-Cartesian base change there is a compatible globally presented obstruction theory,
with a given cotangent presentation, whose resolution is the termwise pullback of the resolution
of the given theory; it has the same ranks. -/
theorem RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e)
    (P' : RelativeDmCotangentPresentation p') :
    ∃ E' : RelativePerfectObstructionTheory p' hX' hB',
      E'.presentation = P' ∧ E.IsBaseChangeCompatible E' g i e ∧
      (∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → E'.HasRanks r₁ r₀) ∧
      (let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hX')
      letI : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (inducedEtaleRingedToposMorphism g hX hX')).choose
      Nonempty ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅
        E'.resolution)) := by
  obtain ⟨-, -, hD₀, hD₁⟩ := E.descent_lowDegree g i e square apex first second comm P'
  exact E.exists_compatibleBaseChange_termwise_of_comparison g i e P' hD₀ hD₁

end HodgeAtoms.Stack
