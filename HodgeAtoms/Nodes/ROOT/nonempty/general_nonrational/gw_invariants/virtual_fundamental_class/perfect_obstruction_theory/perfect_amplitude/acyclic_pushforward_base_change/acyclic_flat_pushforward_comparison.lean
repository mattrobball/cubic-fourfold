module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison_positive_cohomology

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a quasi-coherent module flat over the base on a quasi-compact morphism with affine
diagonal, positive cohomology vanishing over affine opens persists under base change, and the
degree-zero comparison is an isomorphism. -/
@[blueprint "acyclic_flat_pushforward_comparison"]
theorem acyclicFlatPushforwardComparison
    {C S C' T : Scheme.{u}} {π : C ⟶ S} {π' : C' ⟶ T}
    {g : T ⟶ S} {g' : C' ⟶ C} (square : IsPullback g' π' π g)
    [QuasiCompact π] (hDiag : IsAffineHom (CategoryTheory.Limits.pullback.diagonal π))
    (E : C.Modules) [E.IsQuasicoherent]
    (hFlat : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (V : C.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S, U) Γ(E, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S, U) Γ(E, V))
    (hAcyclic : ∀ (U : S.Opens), IsAffineOpen U → ∀ (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) :
    IsIso ((Scheme.Modules.pushforwardBaseChange square.toCommSq).app E) ∧
      ∀ (V : T.Opens), IsAffineOpen V → ∀ (i : ℕ), 1 ≤ i →
        Subsingleton (Scheme.Modules.cohomologyOn
          ((Scheme.Modules.pullback g').obj E) i (π' ⁻¹ᵁ V)) := by
  exact ⟨
    acyclicFlatPushforwardComparisonDegreeZero square hDiag E hFlat hAcyclic,
    acyclicFlatPushforwardComparisonPositiveCohomology square hDiag E hFlat hAcyclic⟩

end HodgeAtoms
