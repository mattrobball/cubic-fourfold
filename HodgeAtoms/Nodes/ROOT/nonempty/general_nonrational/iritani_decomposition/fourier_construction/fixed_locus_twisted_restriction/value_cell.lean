module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of sections is invariant under a change of section
by a two-cell compatible with the given projection cells. -/
theorem bigJFixed_value_cell {M U : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U (schemeStack Y))
    (s r : StackInGroupoids.Hom M U)
    (c : Cell(M,M;Pseudofunctor.StrongTrans.id M.toSchPseudofunctor,s.vcomp π))
    (d : Cell(M,M;Pseudofunctor.StrongTrans.id M.toSchPseudofunctor,r.vcomp π))
    {y : StackInGroupoids.Hom M (schemeStack Y)}
    (a : Cell(M,schemeStack Y;s.vcomp F,y)) (b : Cell(M,schemeStack Y;r.vcomp F,y))
    (κ : Cell(M,U;s,r))
    (hd : d = c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π)
    (Z : D[schemeStack Y]) :
    mapValue hM hU (SDM Y) π F s c a Z = mapValue hM hU (SDM Y) π F r d b Z := by
  let N := (dmStackDerivedPullback F (SDM Y) hU).obj Z
  let R := (R*(π,hM,hU)).obj N
  have hw := dmDerivedPullbackCompIso_whiskerRight_app hM hU hM π κ R
  have ha : a = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ b := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro v
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := Y) v _ _
  have hw' := dmDerivedPullbackCompIso_whiskerRight_app (SDM Y) hU hM F κ Z
  have ht := (Iso.inv_hom_id_app (dmDerivedPullbackCompIso F r (SDM Y) hU hM) Z)
  have hr : (dmDerivedPullbackCompIso F s (SDM Y) hU hM).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism (SDM Y) hM (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F)).hom.app Z =
      (dmEtaleDerivedTwoMorphism hU hM κ).hom.app N ≫
        (dmDerivedPullbackCompIso F r (SDM Y) hU hM).inv.app Z := by
    apply (cancel_mono ((dmDerivedPullbackCompIso F r (SDM Y) hU hM).hom.app Z)).mp
    rw [Category.assoc,hw',Iso.inv_hom_id_app_assoc,Category.assoc,ht]
    exact (Category.comp_id _).symm
  rw [mapValue_eq,mapValue_eq,mapEvaluation_eq,mapEvaluation_eq,hd,ha]
  simp only [Iso.trans_hom,NatTrans.comp_app,dmEtaleDerivedTwoMorphism_trans_app,Category.assoc]
  rw [reassoc_of% hr,reassoc_of% hw]
  erw [NatTrans.naturality_assoc]
end HodgeAtoms.Stack
