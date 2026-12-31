module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.expected_dimension
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_flat
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_smooth
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.nodal_center
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.finite_of_atlas_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public noncomputable section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver B₀)

theorem qrrMarkedDM {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM)
    (ρ : StackOver.Hom U(W,M(Y,n,β)) M(Y,n,β)) (hρ : ρ.left = W.π)
    (B : NodalSchemeChart W.π)
    (et : IsRepresentableWith (HoldsViaSome @Etale) B.toBase)
    (sur : IsRepresentableWith (HoldsViaSome @Surjective) B.toBase) :
    IsSeparatedDMFiniteType U(W,M(Y,n,β)) := by
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) B.toBase :=
    ⟨et.1, et.2.1, fun T s => by
      obtain ⟨R, p, hp⟩ := et.2.2 T s
      exact ⟨R, p, @AlgebraicGeometry.Etale.instSmooth _ _ _ hp⟩⟩
  have := B.baseCompact
  have := B.prestable
  have h := stableMapDMRealization_dm Y n β
  have := atlasStr_locallyOfFiniteType_of_isFiniteTypeStack h.2.2 ⟨B.base, B.toBase, sm, sur⟩
  refine isSeparatedDMFiniteType_of_atlas_square _ _ h ρ B.toBase et sur sm B.family B.toCurve ?_
  rw [hρ]
  exact ⟨B.cartesian.square, B.cartesian.apex_eq, B.cartesian.fst_heq, B.cartesian.snd_heq⟩


end HodgeAtoms
