module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

/-- Modify the gluing isomorphism by a parameter on the entire fibre product.
The resulting morphism over the base preserves both projections strictly. -/
theorem exists_twoFiberProduct_twist {B : Scheme.{u}} {X Y Z : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Z Y)
    (e : (snd.{u + 1, u} f.left g.left ≫ g.left) ≅ (snd.{u + 1, u} f.left g.left ≫ g.left)) :
    ∃ τ : StackOver.Hom (StackOver.twoFibreProduct f g) (StackOver.twoFibreProduct f g),
      τ.left.vcomp (StackOver.twoFibreProductFst f g).left =
        (StackOver.twoFibreProductFst f g).left ∧
      τ.left.vcomp (StackOver.twoFibreProductSnd f g).left =
        (StackOver.twoFibreProductSnd f g).left ∧
      τ.left = lift.{u + 1, u} f.left g.left (fst.{u + 1, u} f.left g.left) (snd.{u + 1, u} f.left g.left)
        (iso.{u + 1, u} f.left g.left ≪≫ e) := by
  let L := lift.{u + 1, u} f.left g.left (fst.{u + 1, u} f.left g.left) (snd.{u + 1, u} f.left g.left)
    (iso.{u + 1, u} f.left g.left ≪≫ e)
  have hL : L.vcomp (StackOver.twoFibreProduct f g).toBase =
      (StackOver.twoFibreProduct f g).toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  exact ⟨Over.homMk L hL, twoFiberProductLift_fst _ _ _ _ _,
    twoFiberProductLift_snd _ _ _ _ _, rfl⟩

end HodgeAtoms.Stack
