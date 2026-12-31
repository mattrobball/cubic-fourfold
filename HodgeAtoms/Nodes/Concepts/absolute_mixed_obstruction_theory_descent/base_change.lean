module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback

public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso.api
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_pullback
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Flat pullback with a specified cotangent presentation and a chain witness for
the very comparison intertwining the obstruction arrows. -/
theorem RelativePerfectObstructionTheory.exists_presentedPullback
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i)
    (P' : RelativeDmCotangentPresentation p') :
    ∃ (E' : RelativePerfectObstructionTheory p' hX' hB') (b : E.Pullback E' g i e),
      E'.presentation = P' ∧
      (∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → E'.HasRanks r₁ r₀) ∧
      Sheaf.IsPresentedCochainPullbackIso (inducedEtaleRingedToposMorphism g hX hX')
        E.resolution E'.resolution b.comparison := by
  obtain ⟨hE₀, hE₁, comparisonZero, comparisonMinusOne⟩ :=
    E.descent_lowDegree g i e square apex first second comm P'
  obtain ⟨R', hGE, hLE, hfl₁, hfl₀, eTerm, comparison, hcomp, hranks⟩ :=
    RelativePerfectObstructionTheory.exists_pulledBackResolution_termwise (hX' := hX') E g
  let E' : RelativePerfectObstructionTheory p' hX' hB' :=
    { presentation := P'
      resolution := R'
      boundedBelow := hGE
      boundedAbove := hLE
      finiteLocallyFreeMinusOne := hfl₁
      finiteLocallyFreeZero := hfl₀
      morphism := comparison.inv ≫
        ((dmStackDerivedPullback g hX hX').map E.morphism ≫
          (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e
            E.presentation P').val)
      isoH0 := by
        haveI := hE₀
        haveI := comparisonZero
        rw [Functor.map_comp, Functor.map_comp]
        infer_instance
      epiHMinus1 := by
        haveI := hE₁
        haveI := comparisonMinusOne
        rw [Functor.map_comp, Functor.map_comp]
        infer_instance }
  have h : comparison.hom ≫ E'.morphism =
      (dmStackDerivedPullback g hX hX').map E.morphism ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e E.presentation P').val :=
    Iso.hom_inv_id_assoc comparison _
  obtain ⟨b⟩ := E.nonempty_pullback_of_flat E' g i e square apex first second comm
    baseFlat ⟨comparison, h⟩
  refine ⟨E', ⟨b.cotangentIsIso, comparison, h⟩, rfl, fun _ _ hr => hranks _ _ hr, ?_⟩
  exact (Sheaf.isPresentedCochainPullbackIso_iff ..).mpr ⟨eTerm, hcomp⟩

end HodgeAtoms.Stack
