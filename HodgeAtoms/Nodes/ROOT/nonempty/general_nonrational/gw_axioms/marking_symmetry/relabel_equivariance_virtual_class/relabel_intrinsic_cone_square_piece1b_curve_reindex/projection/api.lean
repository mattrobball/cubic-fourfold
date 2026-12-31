module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- Forgetting the additional section commutes with relabelling the marked points. -/
noncomputable def curveReindex_projection_iso (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (curvePseudofunctorReindex n σ ≫ MarkedCurveSections.projection n) ≅
      (MarkedCurveSections.projection n ≫ markedCurveStackReindex n σ) := by
  refine Pseudofunctor.StrongTrans.isoMk (fun b => Iso.refl _) ?_
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  change Curve n (unop a.as) at X
  let Y : Curve n b.as.unop := ((curvePseudofunctor n).map f).toFunctor.obj X
  let R := ((markedCurveStackReindex n σ).app b).toFunctor
  let W : Curve n a.as.unop := (reindexCurveFunctor σ a.as.unop).obj X
  let forgetF := Functor.Elements.π (sections n b.as.unop)
  let M := ((markedCurveStack n).map f).toFunctor
  change 𝟙 _ ≫ 𝟙 _ ≫ R.map (𝟙 Y.obj) ≫ 𝟙 _ ≫
        ((markedCurveStackReindex n σ).naturality f).hom.toNatTrans.app X.obj ≫ 𝟙 _ =
    (𝟙 _ ≫ forgetF.map ((curvePseudofunctorReindexNatIso n σ f).hom.toNatTrans.app X) ≫
       𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ M.map (𝟙 W.obj)
  erw [R.map_id Y.obj, M.map_id W.obj]
  simp only [Category.id_comp, Category.comp_id]
  rw [markedCurveStackReindex_naturality_hom_app, curvePseudofunctorReindexNatIso_hom_app]
  change (ShrinkHoms.functor _).map
    ((markedCurveFamiliesReindexNatIso n σ f).hom.app X.obj) = _
  rw [markedCurveFamiliesReindexNatIso_hom_app]
  simp only [eqToIso.hom, eqToHom_map]
  exact (Category.comp_id _).symm

end HodgeAtoms.Stack
