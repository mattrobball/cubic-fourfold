module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A generic Artinian length of the scheme-theoretic inverse image (X ×_Y V)
at a generic atlas point lying over the generic point of the reduced component `Z`. -/
@[blueprint "HodgeAtoms.Stack.HasFlatPullbackLength"]
def HasFlatPullbackLength {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X) (m : ℚ) : Prop :=
  let i := (V.W.inclusionOver Y).left
  IsInverseImageComponent f V Z ∧
    ∃ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
      (p : (schemeStack A).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left i)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ (a : A), a ∈ genericPoints A ∧
        IsSubstackGenericPointImage X.X Z.W
          (dmFiniteTypeProperStacks.pointOfScheme X.X A
            (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left i)) a) ∧
        m = ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ)

end HodgeAtoms.Stack
