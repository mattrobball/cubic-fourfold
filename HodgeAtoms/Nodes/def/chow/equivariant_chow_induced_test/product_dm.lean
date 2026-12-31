module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product_public.coherentActionTwoFibreProduct
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => SplitTorus.groupScheme k (ULift (Fin r))

/-- Equivariant two-fibre products over separated finite-type DM stacks are
realized by separated finite-type DM stacks with the same torus action diagram. -/
theorem equivariantDMStack_twoFibreProduct_exists (X Y Z : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Z.action.action) (g : Y.action.action ⟶ Z.action.action) :
    ∃ E : AffineEquivariantDMStack k r, E.action.action =
      coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj Tgrp) f g := by
  let J := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor
  let L := TauCeti.Stack.twoFiberProduct.{u + 1, u} (J.whiskerLeft f) (J.whiskerLeft g)
  have hs := coherentActionTwoFibreProduct_isFppfSliceStack Tgrp Z.stack X.stack Y.stack
    Z.action X.action Y.action f g
  let W : FppfSliceStack S := ⟨L, hs⟩
  let A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val :=
    ⟨(coherentActionTwoFibreProductAction Tgrp f g).action,
      (coherentActionTwoFibreProductAction Tgrp f g).restrict.trans
        (singleObjSection_comp_coherentActionTwoFibreProduct_slice f g)⟩
  refine ⟨⟨W, A, ?_⟩, coherentActionTwoFibreProductAction_action Tgrp f g⟩
  let Lstack := StackOver.ofSlice W.val W.property.1 W.property.2
  let a := coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action f
  let b := coherentActionUnderlyingMap Tgrp Y.stack Y.action Z.stack Z.action g
  let p := coherentActionUnderlyingMap Tgrp W A X.stack X.action
    (coherentActionTwoFibreProductFst Tgrp f g)
  have hsq := coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian Tgrp
    Z.stack.property.1 X.stack.property.1 Y.stack.property.1
    Z.stack.property.2 X.stack.property.2 Y.stack.property.2
    Z.action X.action Y.action f g W.property.1 W.property.2 A.restrict
  obtain ⟨e, hequiv, -, ⟨j, _⟩⟩ := exists_apex_equivalence_both_edges
    (stackTwoFibreProductCartesianCell_isTwoCartesian a.left b.left) hsq
  let eOver : StackOver.Hom (StackOver.twoFibreProduct a b) Lstack :=
    CategoryTheory.Over.homMk e (by
      apply strongTrans_eq_of_pt
      intro T x
      have h1 : Lstack.str ((e.app (.mk (op T))).toFunctor.obj x) =
          X.toStackOver.str (((e.vcomp p.left).app (.mk (op T))).toFunctor.obj x) :=
        (p.str_app T ((e.app (.mk (op T))).toFunctor.obj x)).symm
      have h2 : X.toStackOver.str (((e.vcomp p.left).app (.mk (op T))).toFunctor.obj x) =
          X.toStackOver.str x.fst :=
        hom_eq (yoneda.obj S)
          ((X.toStackOver.toBase.app (.mk (op T))).toFunctor.map
            ((j.app (.mk (op T))).toNatTrans.app x))
      exact h1.trans h2)
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv eOver
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr (fun T => hequiv (op T)))
    (twoFibreProduct_dmFiniteType Y.isDM Z.isDM X.isDM b a)

end HodgeAtoms.Stack
