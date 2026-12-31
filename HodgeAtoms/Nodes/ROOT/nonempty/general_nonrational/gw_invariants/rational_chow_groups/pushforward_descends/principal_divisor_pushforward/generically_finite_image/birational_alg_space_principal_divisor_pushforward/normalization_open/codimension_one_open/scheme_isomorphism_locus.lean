module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.dvr_of_normal_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.isomorphism_over_dvr_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.spread_local_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.birational_principal_divisor_pushforward.codimension_one_isomorphism.maximal_isomorphism_locus

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- For a proper birational morphism of integral schemes with Noetherian normal target, the
maximal open isomorphism locus contains every codimension-one point. -/
@[blueprint "birational_alg_space.codimension_one_open.scheme_isomorphism_locus"]
theorem birational_algSpace_codimension_one_open_scheme_isomorphism_locus
    (W W' : Scheme.{u}) [IsIntegral W] [IsIntegral W'] [IsNoetherian W]
    (h : W' ⟶ W) [IsProper h]
    (hgen : h.base (genericPoint W') = genericPoint W)
    (hbir : IsIso (h.stalkMap (genericPoint W')))
    (hnormal : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) :
    ∃ Wloc : W.Opens,
      (∀ y : W, ringKrullDim (W.presheaf.stalk y) = 1 → y ∈ Wloc.carrier) ∧
      IsIso (h ∣_ Wloc) := by
  set Wloc : W.Opens := sSup {V : W.Opens | IsIso (h ∣_ V)} with hWloc
  have hmax := HodgeAtoms.maximal_isomorphism_locus (X := W') (Y := W) h
  refine ⟨Wloc, fun y hy => ?_, hmax.2.1⟩
  have hdvr := birational_algSpace_codimension_one_open_dvr_of_normal_stalk W hnormal y hy
  have hbc := birational_algSpace_codimension_one_open_isomorphism_over_dvr_point W W' h hgen
    hbir y
  obtain ⟨V, hyV, hV⟩ :=
    birational_algSpace_codimension_one_open_spread_local_isomorphism W W' h hgen hbir y hbc
  exact hmax.2.2 V hV hyV

end HodgeAtoms.Stack
