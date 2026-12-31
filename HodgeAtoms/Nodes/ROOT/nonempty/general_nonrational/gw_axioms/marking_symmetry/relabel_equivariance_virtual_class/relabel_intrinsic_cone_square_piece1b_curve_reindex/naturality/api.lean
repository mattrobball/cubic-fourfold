module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The component of the naturality isomorphism of the curve reindexing, unfolded to the
equality comparison of the underlying families and sections. -/
lemma curvePseudofunctorReindexNatIso_hom_app (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (X : (MarkedCurveSections.curvePseudofunctor.{u} n).obj a) :
    (curvePseudofunctorReindexNatIso n σ f).hom.toNatTrans.app X =
      (eqToIso (curveRestrictReindexObjEq_aux n σ f.as X)).hom := by
  unfold curvePseudofunctorReindexNatIso
  simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
    NatIso.ofComponents_hom_app]

end HodgeAtoms.Stack
