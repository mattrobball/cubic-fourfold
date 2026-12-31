module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A specialization of points of a separated finite-type Deligne-Mumford stack
over a scheme is witnessed in a single scheme chart: for `y ⤳ z` in the point
space of such a stack `Y` over `B`, there are a scheme `T`, a chart
`t : h_T ⟶ Y` and points `η ⤳ ξ` of `T` mapping to `y` and `z` respectively.
Step of `flat_morphism_dm_stacks_generalizingMap`. The separated and
finite-type hypotheses are needed: for absolute Deligne-Mumford stacks the
claim is false, e.g. for `[A^1 / ℤ]` with `ℤ` acting by translations. -/
@[blueprint "dm_stack_specialization_chart_witness"]
theorem dmStack_specialization_chart_witness {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {y z : dmFiniteTypeProperStacks.points Y.X}
    (hyz : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Y.X) y z) :
    ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X) (η ξ : T),
      η ⤳ ξ ∧ dmFiniteTypeProperStacks.pointOfScheme Y.X T t η = y ∧
        dmFiniteTypeProperStacks.pointOfScheme Y.X T t ξ = z := by
  obtain ⟨U, p, hpE, hpS⟩ := hY.1.exists_etale_atlas
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨h1, h2, h3⟩ := hpE
    refine ⟨h1, h2, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := h3 T t
    refine ⟨R, ?_⟩
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    exact (holdsViaSome_iff_exists R.toBase).mpr ⟨π, by haveI := hπ; exact inferInstance⟩
  let A : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, p, hpSmooth, hpS⟩
  obtain ⟨-, -, hsurj⟩ := points_atlas_and_space_agreement.2 A
  obtain ⟨ξ, hξ⟩ := hsurj z
  rw [dmFiniteTypeProperStacks_pointOfScheme] at hξ
  obtain ⟨η, hηsp, hη⟩ := etaleAtlas_lift_generization Y hY p hpE hpS ξ y (by
    rw [hξ]
    exact hyz)
  refine ⟨U, p, η, ξ, hηsp, ?_, ?_⟩
  · rw [dmFiniteTypeProperStacks_pointOfScheme]
    exact hη
  · rw [dmFiniteTypeProperStacks_pointOfScheme]
    exact hξ

end HodgeAtoms.Stack
