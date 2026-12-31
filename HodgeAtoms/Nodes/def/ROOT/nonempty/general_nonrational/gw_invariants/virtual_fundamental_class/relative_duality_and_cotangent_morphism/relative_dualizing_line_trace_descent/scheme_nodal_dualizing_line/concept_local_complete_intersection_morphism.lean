module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth.h1cotangent_injective_of_etale.concept_koszul_regular_sequence
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.KoszulComplex.Basic

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A scheme morphism is a local complete intersection morphism when it locally factors as a
Koszul-regular closed immersion followed by a smooth morphism. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.concept_local_complete_intersection_morphism"]
def isLocalCompleteIntersectionMorphism {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
    ∃ (P : Scheme.{u}) (p : P ⟶ S), Smooth p ∧
      ∃ (i : U.toScheme ⟶ P), IsClosedImmersion i ∧
        U.ι ≫ f = i ≫ p ∧
        ∀ y : P, ∃ (V : P.affineOpens), y ∈ (V : P.Opens) ∧
          ∃ (n : ℕ) (s : Fin n → Γ(P, V)),
            Ideal.span (Set.range s) = i.ker.ideal V ∧
              HodgeAtoms.isKoszulRegularSequence (Γ(P, V)) n s

end HodgeAtoms
