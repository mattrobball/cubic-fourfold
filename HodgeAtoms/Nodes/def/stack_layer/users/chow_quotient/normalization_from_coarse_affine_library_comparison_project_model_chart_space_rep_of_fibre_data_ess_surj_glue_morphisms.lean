module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_chart_descent

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Gluing a morphism into a scheme along a smooth surjective cover: if `q : Z ⟶ T` is smooth
and surjective and `r : Z ⟶ M` has equal pullbacks to `Z ×_T Z`, then `r` descends to a morphism
`T ⟶ M` (the sheaf condition for the Yoneda presheaf of `M` for the fppf topology, applied to
the single flat, locally of finite presentation, surjective cover `q`). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_glue_morphisms"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_glue_morphisms
    {T Z M : Scheme.{u}} (q : Z ⟶ T) (hq : Smooth q) (hqsurj : Surjective q)
    (r : Z ⟶ M) (hcompat : pullback.fst q q ≫ r = pullback.snd q q ≫ r) :
    ∃ x : T ⟶ M, q ≫ x = r := by
  haveI : Smooth q := hq
  haveI : Surjective q := hqsurj
  obtain ⟨x, hx, -⟩ := HodgeAtoms.Stack.glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_chartDescent
    q inferInstance inferInstance inferInstance r hcompat
  exact ⟨x, hx⟩

end HodgeAtoms.Stack.IntegralSubstack
