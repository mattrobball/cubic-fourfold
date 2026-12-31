module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.def.stack_layer.two_fibre_product_lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.def.stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- The product `Y × A¹` of a stack over `K` with the affine line, as a stack over `K`. -/
noncomputable def arrowHomotopyProdA1 (Y : StackOver (Spec (CommRingCat.of K))) :
    StackOver (Spec (CommRingCat.of K)) :=
  StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL (arrowHomotopyA1Stack (K := K)))

/-- The first projection `Y × A¹ → Y`. -/
noncomputable def arrowHomotopyProdFst (Y : StackOver (Spec (CommRingCat.of K))) :
    StackOver.Hom (arrowHomotopyProdA1 (K := K) Y) Y :=
  StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL (arrowHomotopyA1Stack (K := K)))

/-- The second projection `Y × A¹ → A¹`. -/
noncomputable def arrowHomotopyProdSnd (Y : StackOver (Spec (CommRingCat.of K))) :
    StackOver.Hom (arrowHomotopyProdA1 (K := K) Y) (arrowHomotopyA1Stack (K := K)) :=
  StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL (arrowHomotopyA1Stack (K := K)))

theorem arrowHomotopyProdA1_isSeparatedDMFiniteType
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y) :
    IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) Y) :=
  twoFibreProduct_dmFiniteType (arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K))
    (baseStackL_dm K) hY
    (toBaseHomL (arrowHomotopyA1Stack (K := K))) (toBaseHomL Y)

/-- The product map `X × A¹ → B × A¹` induced by `p : X → B`. -/
noncomputable def arrowHomotopyProdMap {X B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) :
    StackOver.Hom (arrowHomotopyProdA1 (K := K) X) (arrowHomotopyProdA1 (K := K) B) := by
  let f : StackOver.Hom (arrowHomotopyProdA1 (K := K) X) B :=
    @CategoryStruct.comp _ _ (arrowHomotopyProdA1 (K := K) X).toOver X.toOver B.toOver
      (arrowHomotopyProdFst (K := K) X) p
  refine (StackOver.twoFibreProductLiftWithCells (toBaseHomL B)
    (toBaseHomL (arrowHomotopyA1Stack (K := K))) f
    (arrowHomotopyProdSnd (K := K) X) ?_).1
  have h : Pseudofunctor.StrongTrans.vcomp (Over.Hom.left f)
        (Over.Hom.left (toBaseHomL B)) =
      Pseudofunctor.StrongTrans.vcomp (Over.Hom.left (arrowHomotopyProdSnd (K := K) X))
        (Over.Hom.left (toBaseHomL (arrowHomotopyA1Stack (K := K)))) := by
    rw [toBaseHomL_left, toBaseHomL_left]
    exact (CategoryTheory.Over.w f).trans
      (CategoryTheory.Over.w (arrowHomotopyProdSnd (K := K) X)).symm
  exact h ▸ Iso.refl _

end HodgeAtoms.Stack
