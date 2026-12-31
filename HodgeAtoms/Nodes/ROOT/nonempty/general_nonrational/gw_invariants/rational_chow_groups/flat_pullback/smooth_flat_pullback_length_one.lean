module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbol.OrderMinimalPrimes

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a representable smooth map each inverse-image component has generic multiplicity one. -/
@[blueprint "smooth_flat_pullback_length_one"]
theorem hasFlatPullbackLength_one_of_smooth
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (f : StackOver.Hom X Y) (hf : IsRepresentableWith (HoldsViaSome @Smooth) f.left)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) :
    HasFlatPullbackLength f V Z 1 := by
  have hX := And.intro Z.isDeligneMumford (And.intro Z.isSeparated Z.isFiniteType)
  have hY := And.intro V.isDeligneMumford (And.intro V.isSeparated V.isFiniteType)
  obtain ⟨A, hA, p, hpE, hpS⟩ := inverse_image_atlas_exists hX hY f V Z hZ
  obtain ⟨a, ha, hgen⟩ := atlas_generic_point hX hY f V Z hZ A p hpE hpS
  refine (HasFlatPullbackLength_iff f V Z 1).mpr
    ⟨hZ, A, hA, p, hpE, hpS, a, ha, hgen, ?_⟩
  -- The map A → V is smooth, but may miss points of V.
  let i := (V.W.inclusionOver Y).left
  let q := p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left i)
  have hq : IsRepresentableWith (HoldsViaSome @Smooth) q :=
    compositionRepresentableEtaleSmooth p _ hpE
      (twoFibreProductSnd_isRepresentableWith (X := X.X) (S := Y.X) (H := V.W.toStack)
        f.left i hf)
  -- A scheme presentation of U ×ᵥ A is étale surjective over A and smooth over U.
  obtain ⟨U, u, huE, huS⟩ := V.etaleAtlas_exists
  haveI : AlgebraicGeometry.IsReduced U := V.etaleAtlases_reduced U u huE huS
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff _).mp huE).2.2 A q
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR
  haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  obtain ⟨S, hS⟩ := ((isRepresentableWith_iff _).mp huS).2.2 A q
  obtain ⟨σ, hσ⟩ := (holdsViaSome_iff_exists _).mp hS
  haveI := etalePresentation_surjective_of_spaceRep R S π σ hσ
  obtain ⟨R', heq, -⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation u q R
  obtain ⟨Q, hQ⟩ := ((isRepresentableWith_iff _).mp hq).2.2 U u
  obtain ⟨e, -⟩ := space_representation_iso_over_base R' Q
  let j := (eqToIso heq).symm ≪≫ e
  let τ : EtalePresentation Q.space := ⟨π.U, π.a ≫ j.hom, π.isEtaleAtlas.comp_iso j⟩
  have hEvery := (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
    Q.isAlgebraicSpace Q.toBase).mp hQ
  haveI : Smooth (yoneda.preimage (τ.a ≫ Q.toBase)) :=
    (holdsViaEvery_iff_forall _).mp hEvery τ
  haveI : AlgebraicGeometry.IsReduced π.U := Scheme.Hom.isReduced_of_smooth (yoneda.preimage (τ.a ≫ Q.toBase))
  haveI : AlgebraicGeometry.IsReduced A := Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective (yoneda.preimage (π.a ≫ R.toBase))
  have hlen := Stacks.Chow.length_self_eq_one_of_isField
    (isField_stalk_of_closure_mem_irreducibleComponents A a ha)
  rw [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A a ha, hlen]
  simp

end HodgeAtoms.Stack
