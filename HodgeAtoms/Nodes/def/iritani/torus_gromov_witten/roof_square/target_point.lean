module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false

/-- A comparison of presentations of the underlying marked curves
carries the point defined by the universal section to the same point. -/
theorem stableMapBaseChange_target_point {T X Y : Scheme.{0}} {n : ℕ}
    {P Q C : Family n T} (δ : Q ≅ P) (a : P ≅ C)
    (s : yoneda.obj T ⟶ (familyOf C).space.left.obj)
    (m : (familyOf P).space.left.obj ⟶ yoneda.obj X)
    (r : (familyOf Q).space.left.obj ⟶ yoneda.obj Y)
    (e : Y ⟶ X) (h : (familyHom δ.hom).left.hom ≫ m = r ≫ yoneda.map e) :
    yoneda.preimage (s ≫ (familyHom (δ ≪≫ a).inv).left.hom ≫ r) ≫ e =
      yoneda.preimage (s ≫ (familyHom a.inv).left.hom ≫ m) := by
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage,
    Iso.trans_inv, familyHom_comp_left_hom_aux, Category.assoc,
    Category.assoc, Category.assoc, ← h]
  have hc : (familyHom δ.inv).left.hom ≫ (familyHom δ.hom).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom_aux, δ.inv_hom_id, familyHom_id_left_hom_aux]
  rw [← Category.assoc _ (familyHom δ.hom).left.hom, hc, Category.id_comp]

end HodgeAtoms.Stack
