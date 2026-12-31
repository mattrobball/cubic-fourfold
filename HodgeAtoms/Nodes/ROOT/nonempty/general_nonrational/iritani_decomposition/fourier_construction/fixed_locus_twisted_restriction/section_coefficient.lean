module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_action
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


variable {S U Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y)
    (F : StackInGroupoids.Hom U Y) (k : StackInGroupoids.Hom U U)
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (z : StackInGroupoids.Hom S U) (n : Cell(S,U; z,z.vcomp k))
    {v : StackInGroupoids.Hom S Y} (θ : Cell(S,Y; z.vcomp F,v))
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶
      (dmStackDerivedPullback F hY hU).obj Z)
    (b : (dmStackDerivedPullback v hY hS).obj Z ⟶ (dmStackDerivedPullback v hY hS).obj Z)

/-- Restrict the coefficient action to the fixed section using its specified two-cell. -/
def bigJFixed_section_coefficient : Prop :=
  let l := (dmDerivedPullbackCompIso F z hY hU hS).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hS θ).hom.app Z
  let x := (dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ
  let s := dmEtaleDerivedTwoMorphism hU hS n ≪≫ dmDerivedPullbackCompIso k z hU hU hS
  l ≫ b = s.hom.app _ ≫ (dmStackDerivedPullback z hU hS).map x ≫ l

theorem bigJFixed_section_coefficient_iff :
    bigJFixed_section_coefficient hU hS hY F k ε z n θ Z χ b ↔
  let l := (dmDerivedPullbackCompIso F z hY hU hS).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hS θ).hom.app Z
  let x := (dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ
  let s := dmEtaleDerivedTwoMorphism hU hS n ≪≫ dmDerivedPullbackCompIso k z hU hU hS
  l ≫ b = s.hom.app _ ≫ (dmStackDerivedPullback z hU hS).map x ≫ l := Iff.rfl

end HodgeAtoms.Stack
