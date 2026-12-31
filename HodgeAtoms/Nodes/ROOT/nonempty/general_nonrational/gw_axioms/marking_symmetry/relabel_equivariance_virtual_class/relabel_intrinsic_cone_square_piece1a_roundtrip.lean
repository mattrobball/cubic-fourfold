module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api

/-!
# Reindexing a marked curve family twice is isomorphic to the identity

`markedCurveFamiliesReindex n σ` renumbers the markings of a family by `σ`. Reindexing by `σ`
and then by `σ⁻¹` returns the same family (`MarkedCurveFamily.reindex_symm_reindex`); the
round trip is packaged here as a natural isomorphism of fibre functors, the input to the
`markedCurveStackReindex n σ ≫ markedCurveStackReindex n σ⁻¹ ≅ 𝟙` equivalence step.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms.Stack

universe u

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Scheme.{u})

/-- Reindexing by `σ` and then by `σ⁻¹` is the identity on objects of the fibre. -/
lemma reindexFibreRoundTripObjEq (X : (markedCurveFamilies.{u} n).obj ⟨op T⟩) :
    ((MarkedCurveSections.reindexFibreFunctor σ T ⋙
        MarkedCurveSections.reindexFibreFunctor σ.symm T)).obj X = X := by
  rw [Functor.comp_obj, MarkedCurveSections.reindexFibreFunctor_obj,
    MarkedCurveSections.reindexFibreFunctor_obj]
  refine ObjectProperty.FullSubcategory.ext (congrArg Core.mk ?_)
  exact MarkedCurveFamily.reindex_symm_reindex σ X.obj.of

/-- Naturality of the object-level round trip. -/
lemma reindexFibreRoundTrip_naturality {X Y : (markedCurveFamilies.{u} n).obj ⟨op T⟩}
    (φ : X ⟶ Y) :
    (MarkedCurveSections.reindexFibreFunctor σ T ⋙
        MarkedCurveSections.reindexFibreFunctor σ.symm T).map φ ≫
        (eqToIso (reindexFibreRoundTripObjEq σ T Y)).hom =
      (eqToIso (reindexFibreRoundTripObjEq σ T X)).hom ≫ φ := by
  apply markedCurveFamilies_hom_ext
  simp only [eqToIso.hom]
  rw [Functor.comp_map]
  rw [markedCurveFamilies_comp_left_hom, markedCurveFamilies_comp_left_hom]
  erw [MarkedCurveSections.reindexFibreFunctor_map_left_hom,
    MarkedCurveSections.reindexFibreFunctor_map_left_hom]
  rw [markedCurveFamilies_eqToHom_left_hom, markedCurveFamilies_eqToHom_left_hom]
  simp only [eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id,
    Category.assoc]
  rw [← Category.assoc, eqToHom_trans]

/-- The round trip by `σ` then `σ⁻¹` is naturally isomorphic to the identity functor of the
fibre. -/
def reindexFibreRoundTripIso :
    (MarkedCurveSections.reindexFibreFunctor σ T ⋙
        MarkedCurveSections.reindexFibreFunctor σ.symm T) ≅
      𝟭 ↥((markedCurveFamilies.{u} n).obj ⟨op T⟩) :=
  NatIso.ofComponents (fun X => eqToIso (reindexFibreRoundTripObjEq σ T X))
    (fun {_X _Y} φ => reindexFibreRoundTrip_naturality σ T φ)

end HodgeAtoms.Stack
