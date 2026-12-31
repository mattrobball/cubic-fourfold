module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_atlas_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The dimension of an inverse-image component is bounded by every two-stage étale scheme
atlas obtained from a chart of the base substack. -/
@[blueprint "flat_pullback_component_dimension_le_from_chart"]
theorem flat_pullback_component_dimension_le_from_chart
    {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (t.vcomp (V.W.inclusionOver Y).left)))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    Z.dimension ≤ topologicalKrullDim U := by
  classical
  -- Compose the two-stage étale atlas into a single étale atlas `q : U ⟶ X ×_Y V`.
  obtain ⟨q, hqE, hqS⟩ := flatPullbackAtlasComp f V t htE htS p hpE hpS
  -- Pull the closed substack `Z ⊆ f⁻¹(V)` back along `q` to a closed subscheme `B_Z ⊆ U`
  -- with an étale surjective atlas `q_Z : B_Z ⟶ Z`.
  obtain ⟨B_Z, i, hi, hBred, qZ, hqZE, hqZS, hqEq, _hpullback, hgeneric⟩ :=
    closed_substack_etale_pullback f V Z hZ.1 U q hqE hqS
  have hEmb : Topology.IsClosedEmbedding i.base := by
    let : AlgebraicGeometry.IsClosedImmersion i := hi
    exact AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i
  have hBdim : topologicalKrullDim B_Z ≤ topologicalKrullDim U :=
    hEmb.isEmbedding.isInducing.topologicalKrullDim_le
  calc
    Z.dimension = topologicalKrullDim B_Z :=
      (Z.dimension_eq_atlas B_Z qZ hqZE hqZS).symm
    _ ≤ topologicalKrullDim U := hBdim

end HodgeAtoms.Stack
