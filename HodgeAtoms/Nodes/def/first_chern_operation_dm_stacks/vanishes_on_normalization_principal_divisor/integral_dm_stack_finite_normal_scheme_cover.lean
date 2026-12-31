module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_scheme_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_normal_scheme_cover_of_finite_scheme_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An integral separated finite-type Deligne–Mumford stack over a field `K` admits a finite
surjective cover by a normal integral separated finite-type scheme over `Spec K`. -/
@[blueprint "integral_dm_stack_finite_normal_scheme_cover"]
theorem integralDMStack_exists_finiteNormalSchemeCover
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (SWhole : IntegralSubstack.IntegralClosedSubstack S)
    (hWhole : SWhole.W.objects.prop = ⊤) :
    ∃ (Z : Over (Spec (CommRingCat.of K)))
      (p : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S),
      IsIntegral Z.left ∧
      IsNormalScheme Z.left ∧
      IsFiniteSurjectiveSchemeCoverDMStack S Z p := by
  obtain ⟨Z, p, hCover⟩ :=
    integralDMStack_exists_finiteSchemeCover S SWhole.isDeligneMumford
      SWhole.isSeparated SWhole.isFiniteType
  exact finiteNormalSchemeCover_of_finiteSchemeCover S SWhole hWhole Z p hCover

end HodgeAtoms.Stack
