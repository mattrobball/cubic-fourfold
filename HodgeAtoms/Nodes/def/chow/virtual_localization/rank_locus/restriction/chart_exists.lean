module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of stacks has a terminal arrow over every scheme point: an object over a
scheme with a closed immersion to the test scheme, terminal among arrows to the test point. -/
@[blueprint "rank_locus_restriction_chart_exists"]
theorem exists_terminal_arrow_of_isClosedImmersion {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hf : IsClosedImmersion f) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (u : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor)
      (c : (Pseudofunctor.CoGrothendieck.map f).obj u ⟶ schemePointObject t),
      AlgebraicGeometry.IsClosedImmersion (show u.base ⟶ T from c.base) ∧
        Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  obtain ⟨R, hR⟩ := hf.2.2 T t
  have hR' : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := hR
  obtain ⟨V, i, e, hi, he⟩ := exists_scheme_of_presheaf_closedImmersion hR'
  have hsq := spaceRep_isTwoCartesian f t R e
  have hh : yoneda.preimage (e.hom ≫ R.toBase) = i := by
    rw [he]
    exact Functor.preimage_map i
  obtain ⟨c, hcbase, hterm⟩ := hsq.exists_terminal_arrow
  refine ⟨_, c, ?_, hterm⟩
  rw [hcbase, hh]
  exact hi

end HodgeAtoms.Stack
