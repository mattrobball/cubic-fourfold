module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
import all HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The defining clauses of a regular closed immersion of stacks of constant codimension. -/
theorem isStackRegularClosedImmersionOfCodimension_iff (d : ℕ) {X Y : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom X Y) :
    IsStackRegularClosedImmersionOfCodimension d i ↔
      IsClosedImmersion i ∧
        Nonempty (SmoothAtlas Y.toSchPseudofunctor) ∧
          ∀ (a : SmoothAtlas Y.toSchPseudofunctor),
            ∀ (U : Scheme.{u}) (j : U ⟶ a.U) [AlgebraicGeometry.IsClosedImmersion j]
              (q : StackInGroupoids.Hom (schemeStack U) X),
              IsTwoCartesian q (schemeStackMap j) i a.map →
              HodgeAtoms.IsRegularClosedImmersion j ∧
                ∀ z : U, ∃ V : a.U.affineOpens, ∃ rs : List Γ(a.U, V),
                  j z ∈ (V : a.U.Opens) ∧ rs.length = d ∧
                    RingTheory.Sequence.IsRegular Γ(a.U, V) rs ∧ Ideal.ofList rs = j.ker.ideal V :=
  Iff.rfl

end HodgeAtoms.Stack
