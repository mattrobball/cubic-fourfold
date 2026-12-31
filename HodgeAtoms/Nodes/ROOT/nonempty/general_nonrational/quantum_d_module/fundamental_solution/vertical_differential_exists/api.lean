module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_models.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_arrow_apply
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_pullback.api

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular HodgeAtoms.Nodes.Concepts
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
local notation "D[" A "]" => schemeStack_isDeligneMumford A

unseal dmModulePullback in
/-- The ordinary realization of étale differentials carries the differential
of every scheme square to the map characterized by the étale derivation equation. -/
theorem schemeEtaleDifferentialModel_exists : Nonempty schemeEtaleDifferentialModel := by
  let R := fun {B U : Scheme.{0}} (p : U ⟶ B) => (schemeOpenRealization_differential p).choose
  refine ⟨⟨fun p => (R p).iso.symm, ?_⟩⟩
  intro A B U V p q f g hp
  have cell := (schemeStackMap_comp_eq g p).symm.trans
    ((congrArg schemeStackMap hp).trans (schemeStackMap_comp_eq q f))
  obtain ⟨m, hd, _⟩ := dmRelativeDifferentialOnSquare (D[B]) (D[U]) (D[A]) (D[V])
    (schemeStackMap p) (schemeStackMap q) (schemeStackMap g) (schemeStackMap f) (eqToIso cell)
  obtain ⟨d, hc, he⟩ := schemeOpenRealization_pullback g (R p) (R q) m
  have de : d = gwDifferentialArrow p q f g hp := by
    apply gwDifferentialArrow_ext p g
    intro W x
    apply ((R q).sections (g ⁻¹ᵁ W)).injective
    rw [gwDifferentialArrow_apply_d]
    refine (he W ((gwUniversalDerivation p).d x)).trans ?_
    exact schemeOpenDifferential_eval_realized p q g m hd W x
  subst d
  have hm := (Iso.eq_inv_comp ((normalChartEtaleModulePullbackComparison g).app (gwCotangentΩ p))).mpr hc
  have hm' := (Iso.eq_inv_comp ((dmModulePullback (schemeStackMap g) (D[U]) (D[V])).mapIso (R p).iso)).mpr hm
  exact (congrArg (DmRelativeDifferentialOnSections (D[B]) (D[U]) (D[A]) (D[V])
    (schemeStackMap p) (schemeStackMap q) (schemeStackMap g)) hm').mp hd

end HodgeAtoms.Stack
