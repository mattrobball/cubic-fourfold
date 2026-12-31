module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pulled-back globally resolved obstruction theory is perfect on a 2-Cartesian base change. -/
@[blueprint "relative_perfect_obstruction_theory_base_change"]
theorem RelativePerfectObstructionTheory.exists_compatibleBaseChange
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
        ∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → E'.HasRanks r₁ r₀ := by
  obtain ⟨R', hGE, hLE, hfl₁, hfl₀, comparison, hranks⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution (hX' := hX') E g
  obtain ⟨hE₀, hE₁, hD₀, hD₁⟩ :=
    RelativePerfectObstructionTheory.descent_lowDegree
      E g i e square apex first second comm P'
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
            epiHMinus1 := ?_ }, rfl, ?_, ?_⟩
  · haveI := hE₀
    haveI := hD₀
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · haveI := hE₁
    haveI := hD₁
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · refine ⟨comparison, ?_⟩
    rw [Iso.hom_inv_id_assoc]
  · intro r₁ r₀ hr
    exact hranks r₁ r₀ hr

end HodgeAtoms.Stack
