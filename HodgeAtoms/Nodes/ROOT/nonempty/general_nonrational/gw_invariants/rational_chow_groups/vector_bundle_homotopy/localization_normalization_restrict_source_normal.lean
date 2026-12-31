module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The fibre product source `S̄ ×_{W̄} W` is normal: the first projection to `S̄` is a
representable open immersion, and normality is read on étale surjective atlases, which
pull back to the normal stack `S̄`. -/
@[blueprint "localization_normalization_restrict_source_normal"]
theorem localizationNormalizationRestrictSourceNormal
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    IsNormalDMStack (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor := by
  intro U p hEt _hSurj
  have hr : representableOpenImmersion (Wbar.W.toStackOver X).X.toSchPseudofunctor
      (W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor r.left :=
    localizationOpenRRepresentable X Z₀ W Wbar r hcart
  have hfstRep : representableOpenImmersion νbar.source.X.toSchPseudofunctor
      (twoFibreProductStack νbar.nu.left r.left).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left) :=
    representableOpenImmersion_of_twoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian νbar.nu.left r.left) hr
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left) := by
    obtain ⟨hSource, hTarget, hReps⟩ := (representableOpenImmersion_iff _).mp hfstRep
    refine ⟨hSource, hTarget, fun T q => ?_⟩
    obtain ⟨R, Us, e, hUopen⟩ := hReps T q
    refine ⟨R, ⟨⟨Us, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    exact @AlgebraicGeometry.Etale.instOfIsOpenImmersion _ _
      (yoneda.preimage (e.inv ≫ R.toBase)) hUopen
  have hcompEt : IsRepresentableWith (HoldsViaSome @Etale)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left)) :=
    compositionRepresentableEtale p _ hEt hfstEt
  exact νbar.normal_etale_chart U _ hcompEt

end HodgeAtoms.Stack
