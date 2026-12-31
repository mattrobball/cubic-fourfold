module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_type_scheme_integral_normalization
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_surjective_cover_compose_finite_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A finite scheme cover of an integral separated finite-type Deligne–Mumford stack over a
field can be refined to one with normal integral source. -/
@[blueprint "finite_normal_scheme_cover_of_finite_scheme_cover"]
theorem finiteNormalSchemeCover_of_finiteSchemeCover
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (SWhole : IntegralSubstack.IntegralClosedSubstack S)
    (hWhole : SWhole.W.objects.prop = ⊤)
    (Z : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S)
    (hCover : IsFiniteSurjectiveSchemeCoverDMStack S Z p) :
    ∃ (Z' : Over (Spec (CommRingCat.of K)))
      (p' : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z'.hom))) S),
      IsIntegral Z'.left ∧
      IsNormalScheme Z'.left ∧
      IsFiniteSurjectiveSchemeCoverDMStack S Z' p' := by
  have hCoverCopy := hCover
  obtain ⟨hDM, hSepStack, hFTStack, hSepZ, hLFTZ, hQCZ, hRep, hSurj⟩ := hCover
  obtain ⟨N, ν, hNorm, hSepN, hLFTN, hQCN, hFin, hSurjN, hCompat⟩ :=
    finiteTypeScheme_exists_integralNormalFiniteSurjective Z hSepZ hLFTZ hQCZ
  exact finiteSurjectiveCover_compose_finiteMorphism S SWhole hWhole Z p hCoverCopy N ν hNorm
    hSepN hLFTN hQCN hFin hSurjN hCompat

end HodgeAtoms.Stack
