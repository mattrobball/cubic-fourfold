module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

variable {U Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (F : StackInGroupoids.Hom U Y) (k : StackInGroupoids.Hom U U)
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶
      (dmStackDerivedPullback F hY hU).obj Z)

/-- The coefficient action on the curve, transposed through pullback along k. -/
noncomputable def bigJFixed_piece_action :
    (dmStackDerivedPullback F hY hU).obj Z ⟶
      (R*(k,hU,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z) :=
  (adj(k,hU,hU)).homEquiv _ _
    ((dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ)

/-- The adjunction formula for the coefficient action. -/
theorem bigJFixed_piece_action_eq :
    bigJFixed_piece_action hU hY F k ε Z χ =
      (adj(k,hU,hU)).homEquiv _ _
        ((dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
          (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ) := by
  unfold bigJFixed_piece_action
  rfl
end HodgeAtoms.Stack
