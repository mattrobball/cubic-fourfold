module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Naturality of the identity constraint for the strong self-transformation of
`markedCurveFamilies n` given by permuting markings by `σ`. Proved separately so the strong
transformation definition elaborates with a fresh heartbeat budget. -/
lemma markedCurveFamiliesReindex_naturality_id (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ (𝟙 a))).hom ≫
      (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom ◁
        ((markedCurveFamilies.{u} n).mapId a).hom =
    ((markedCurveFamilies.{u} n).mapId a).hom ▷
        (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom ≫
      (λ_ (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom).hom ≫
        (ρ_ (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom).inv := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  apply markedCurveFamilies_hom_ext
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, markedCurveFamiliesReindexNatIso_hom_app,
    Functor.toCatHom_toFunctor,
    eqToIso.hom, eqToHom_refl, Category.comp_id]
  rw [markedCurveFamilies_comp_left_hom]
  rw [markedCurveFamilies_comp_left_hom]
  rw [markedCurveFamilies_eqToHom_left_hom]
  rw [markedCurveFamilies_id_left_hom]
  rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]
  rw [markedCurveFamilies_mapId_hom_app_left_hom]
  rw [markedCurveFamilies_mapId_hom_app_left_hom]
  refine Eq.trans ?_ (Category.comp_id _).symm
  apply eq_of_heq
  simp only [eqToHom_comp_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
  exact markedCurveFamilies_reindex_pullback_fst_heq n σ a X

end HodgeAtoms.Stack
