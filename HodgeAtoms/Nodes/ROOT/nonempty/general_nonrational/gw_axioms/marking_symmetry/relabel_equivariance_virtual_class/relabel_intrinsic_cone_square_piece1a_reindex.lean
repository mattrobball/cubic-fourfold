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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_naturality_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_naturality_comp_app

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Coherence of the naturality isomorphism at a composite of arrows. -/
lemma markedCurveFamiliesReindex_naturality_comp (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ (f ≫ g))).hom ≫
      Bicategory.whiskerLeft (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom
        ((markedCurveFamilies.{u} n).mapComp f g).hom =
    Bicategory.whiskerRight ((markedCurveFamilies.{u} n).mapComp f g).hom
        (MarkedCurveSections.reindexFibreFunctor σ c.as.unop).toCatHom ≫
      (α_ _ _ _).hom ≫
      Bicategory.whiskerLeft ((markedCurveFamilies.{u} n).map f)
        (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ g)).hom ≫
      (α_ _ _ _).inv ≫
      Bicategory.whiskerRight
        (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ f)).hom
        ((markedCurveFamilies.{u} n).map g) ≫
      (α_ _ _ _).hom := by
  apply Cat.Hom₂.ext
  ext X
  apply markedCurveFamilies_hom_ext
  exact markedCurveFamiliesReindex_naturality_comp_app n σ f g X

/-- Strong self-transformation on `markedCurveFamilies n` given by permuting markings by `σ`. -/
def markedCurveFamiliesReindex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    markedCurveFamilies.{u} n ⟶ markedCurveFamilies.{u} n where
  app T := (MarkedCurveSections.reindexFibreFunctor σ T.as.unop).toCatHom
  naturality {a b} f := Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ f)
  naturality_naturality {a b} f g η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  naturality_id a := markedCurveFamiliesReindex_naturality_id n σ a
  naturality_comp {a b c} f g := markedCurveFamiliesReindex_naturality_comp n σ f g

end HodgeAtoms.Stack
