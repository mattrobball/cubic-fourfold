module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_function_field_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational_field

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The function-field isomorphism of the restricted datum: `κ(W) ≃ κ(W̄)` (pullback
along the open immersion `r`), followed by the field isomorphism of `ν̄`, followed by
the identification of `κ(S̄)` with `κ(S̄ ×_{W̄} W)` along the open first projection; it
is pullback along the birational projection because all three identifications are, on
a common chart through the birational opens. -/
@[blueprint "localization_normalization_restrict_field"]
theorem localizationNormalizationRestrictField
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left))
    (SW : IntegralClosedSubstack (StackOver.twoFibreProduct νbar.nu r))
    (hSW : SW.W.objects.prop = ⊤)
    (V' : StackOver (Spec (CommRingCat.of K)))
    (o' : StackOver.Hom V' (W.W.toStackOver (Z₀.openComplement X).1))
    (hopen : dmStackOpenImmersion (W.W.toStackOver (Z₀.openComplement X).1) V' o')
    (hdense : letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      DenseRange (Classical.choose
        (points_map_continuous (Y := W.W.toStack) o'.left)))
    (hequiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := twoFibreProductStack (StackOver.twoFibreProductSnd νbar.nu r).left o'.left)
        (Y := V'.X)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (StackOver.twoFibreProductSnd νbar.nu r).left o'.left)) :
    ∃ φ : substackFunctionField (Z₀.openComplement X).1 W ≃+*
        substackFunctionField (StackOver.twoFibreProduct νbar.nu r) SW,
      normalizationFieldPullback (Z₀.openComplement X).1 W
        (StackOver.twoFibreProduct νbar.nu r) SW
        (StackOver.twoFibreProductSnd νbar.nu r) V' o' φ := by
  have hpts := Classical.choose_spec
    (points_map_continuous (Y := W.W.toStack) o'.left)
  have hdense' :
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V'.X) :=
        dmFiniteTypeProperStacks.pointsTopology V'.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.W.toStack
      ∃ f : dmFiniteTypeProperStacks.points V'.X →
          dmFiniteTypeProperStacks.points W.W.toStack,
        Continuous f ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V'.X) (s : T),
            f (dmFiniteTypeProperStacks.pointOfScheme V'.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
                (t.vcomp o'.left) s) ∧
          DenseRange f) :=
    ⟨Classical.choose (points_map_continuous (Y := W.W.toStack) o'.left),
      hpts.1, hpts.2, hdense⟩
  exact normalization_from_coarse_affine_birational_field
    (Z₀.openComplement X).1 W (StackOver.twoFibreProduct νbar.nu r) SW hSW
    (StackOver.twoFibreProductSnd νbar.nu r) V' o' hopen hdense'
    (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hequiv b.unop)

end HodgeAtoms.Stack
