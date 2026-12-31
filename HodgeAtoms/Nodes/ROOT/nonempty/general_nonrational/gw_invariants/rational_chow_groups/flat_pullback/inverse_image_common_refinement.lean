module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_witnesses_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_common_refinement_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_etale_generic_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given two locally Noetherian étale surjective scheme atlases of the inverse image
`X ×_Y V`, with generic points `a` and `b` whose images in `|X|` under `A → P → X` and
`C' → P → X` are each a scheme-witnessed image of a generic point of `|Z|`
(`IsSubstackGenericPointImage`), there is a locally Noetherian scheme étale over both
atlases, with a generic point over the two atlas points. -/
@[blueprint "dm_stack_inverse_image_common_refinement"]
theorem inverseImageAtlasCommonRefinement
    {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
    (p : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (a : A) (hagen : a ∈ genericPoints A)
    (hT : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a))
    (C' : Scheme.{u}) (hC' : IsLocallyNoetherian C')
    (q : (schemeStack C').toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hqe : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqs : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (b : C') (hbgen : b ∈ genericPoints C')
    (hT' : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X C'
        (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) b)) :
    ∃ (C : Scheme.{u}) (hC : IsLocallyNoetherian C) (u : C ⟶ A) (v : C ⟶ C') (c : C),
      c ∈ genericPoints C ∧ AlgebraicGeometry.Etale u ∧ AlgebraicGeometry.Etale v ∧
        u c = a ∧ v c = b := by
  classical
  let _ : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
  let _ : Y.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.X.isStack
  let _ : V.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.W.toStack.isStack
  let P : StackInGroupoids.{u} :=
    { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left
      isGroupoid := fun T => hpe.2.1 T
      isStack := twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology f.left (V.W.inclusionOver Y).left }
  have hP : dmFiniteTypeProperStacks.pointOfScheme P A p a =
      dmFiniteTypeProperStacks.pointOfScheme P C' q b := by
    exact inverseImageWitnessesSamePoint f V Z A p a hT C' q b hT'
  obtain ⟨C, hC, u, v, c, hue, hve, huc, hvc⟩ :=
    inverseImageAtlasCommonRefinementOfSamePoint (P := P) A hA p hpe a C' hC' q hqe b hP
  have hcgen : c ∈ genericPoints C := schemeEtaleGenericPointLift hA u hue hagen huc
  exact ⟨C, hC, u, v, c, hcgen, hue, hve, huc, hvc⟩

end HodgeAtoms.Stack
