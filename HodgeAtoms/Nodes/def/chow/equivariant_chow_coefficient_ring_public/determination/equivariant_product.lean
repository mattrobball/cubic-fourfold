module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- An equivariant fibre product of separated finite-type DM stacks can be chosen
so that both the underlying square and the square of action quotients are Cartesian. -/
theorem exists_equivariantDMStack_twoFibreProduct (X Y B : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ B.action.action) (g : Y.action.action ⟶ B.action.action) :
    ∃ (W : AffineEquivariantDMStack k r) (p : W.action.action ⟶ X.action.action)
      (q : W.action.action ⟶ Y.action.action),
      IsTwoCartesian
        (coherentActionUnderlyingMap Tgrp W.stack W.action X.stack X.action p).left
        (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action q).left
        (coherentActionUnderlyingMap Tgrp X.stack X.action B.stack B.action f).left
        (coherentActionUnderlyingMap Tgrp Y.stack Y.action B.stack B.action g).left ∧
      IsTwoCartesian (equivariantQuotientMap W X p) (equivariantQuotientMap W Y q)
        (equivariantQuotientMap X B f) (equivariantQuotientMap Y B g) := by
  let J := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor
  have groupoid (Z : AffineEquivariantDMStack k r) (V : (Over S)ᵒᵖ) :
      IsGroupoid ((J.comp Z.action.action).obj ⟨V⟩) := by
    unfold J
    rw [Z.action.restrict]
    exact Z.stack.property.1 V
  have stack (Z : AffineEquivariantDMStack k r) :
      (J.comp Z.action.action).IsStack (Scheme.fppfTopology.over S) := by
    unfold J
    rw [Z.action.restrict]
    exact Z.stack.property.2
  let L : FppfSliceStack S :=
    ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} (J.whiskerLeft f) (J.whiskerLeft g),
      fun V => by
        have := groupoid X V
        have := groupoid Y V
        have := groupoid B V
        infer_instance,
      by
        have := stack X
        have := stack Y
        have := stack B
        exact twoFibreProduct_isStack _ _ _⟩
  let A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) L.val :=
    ⟨(coherentActionTwoFibreProductAction Tgrp f g).action,
      (coherentActionTwoFibreProductAction Tgrp f g).restrict.trans
        (singleObjSection_comp_coherentActionTwoFibreProduct_slice f g)⟩
  let p : A.action ⟶ X.action.action := coherentActionTwoFibreProductFst Tgrp f g
  let q : A.action ⟶ Y.action.action := coherentActionTwoFibreProductSnd Tgrp f g
  let F := coherentActionUnderlyingMap Tgrp X.stack X.action B.stack B.action f
  let G := coherentActionUnderlyingMap Tgrp Y.stack Y.action B.stack B.action g
  let P := coherentActionUnderlyingMap Tgrp L A X.stack X.action p
  let Q := coherentActionUnderlyingMap Tgrp L A Y.stack Y.action q
  have hs : IsTwoCartesian P.left Q.left F.left G.left :=
    coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian Tgrp
      B.stack.property.1 X.stack.property.1 Y.stack.property.1
      B.stack.property.2 X.stack.property.2 Y.stack.property.2
      B.action X.action Y.action f g L.property.1 L.property.2 A.restrict
  have hL : IsSeparatedDMFiniteType (StackOver.ofSlice L.val L.property.1 L.property.2) := by
    obtain ⟨e, he, -⟩ := exists_equiv_over_of_isTwoCartesian
      (StackOver.twoFibreProductFst F G).left (StackOver.twoFibreProductSnd F G)
      P.left Q (stackTwoFibreProductCartesianCell_isTwoCartesian F.left G.left) hs
    exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e he
      (twoFibreProduct_dmFiniteType Y.isDM B.isDM X.isDM G F)
  refine ⟨⟨L, A, hL⟩, p, q, hs, ?_⟩
  let α : A.action ⟶ (coherentActionTwoFibreProductAction Tgrp f g).action :=
    Pseudofunctor.StrongTrans.id A.action
  have hα : ∀ x, (α.app x).toFunctor.IsEquivalence := fun _ => by
    change (𝟭 _).IsEquivalence
    infer_instance
  have hsq := stackActionQuotient_twoFibreProduct_isTwoCartesian Tgrp
    B.stack X.stack Y.stack L B.action X.action Y.action A f g α hα
  obtain ⟨i⟩ := stackActionQuotientMap_congr Tgrp L X.stack A X.action (α ≫ p) p (λ_ p)
  obtain ⟨j⟩ := stackActionQuotientMap_congr Tgrp L Y.stack A Y.action (α ≫ q) q (λ_ q)
  exact isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot j (Iso.refl _)
    (isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot i (Iso.refl _) hsq)))

end HodgeAtoms.Stack
