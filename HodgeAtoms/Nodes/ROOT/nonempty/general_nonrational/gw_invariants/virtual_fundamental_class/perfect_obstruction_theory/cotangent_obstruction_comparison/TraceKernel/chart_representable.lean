module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.pasted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

public section

namespace HodgeAtoms.Stack
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Representability of the curve projection persists on a test chart over the curve base. -/
theorem traceKernel_chart_representable {M N C T : StackInGroupoids.{u}}
    (p : M.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (g : T.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (h : T.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (γ : g ≫ q ≅ h) {P : BaseHomProperty.{u}}
    (hρ : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p q)) :
    IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p h) := by
  let sw := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} q p
  haveI : ∀ b, (sw.app b).toFunctor.IsEquivalence :=
    fun b => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ b
  have hπ : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q p) :=
    isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u+1,u} q p)
      (IsRepresentableWith.comp_equivalence sw.equivalenceOfIsEquivalence hρ)
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q p
  let ρ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q p
  let r := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π g
  let s := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π g
  let θ : (r ≫ ρ) ≫ p ≅ s ≫ h :=
    Pseudofunctor.StrongTrans.associator r ρ p ≪≫
    Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} q p).symm ≪≫
    (Pseudofunctor.StrongTrans.associator r π q).symm ≪≫
    Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} π g) q ≪≫
    Pseudofunctor.StrongTrans.associator s g q ≪≫ Bicategory.whiskerLeftIso s γ
  let L := twoFibreProductLift.{u,u+1,u,u+1} p h (r ≫ ρ) s θ
  exact isRepresentableWith_of_equiv_precomp L
    (twoFibreProductLift_pasted_isEquivalence q p g h γ)
    (twoFibreProductLift_sndIso p h (r ≫ ρ) s θ)
    (twoFibreProductSnd_isRepresentableWith (X := twoFibreProductStack q p)
      (S := C) (H := T) π g hπ)

end HodgeAtoms.Stack
