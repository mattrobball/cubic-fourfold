module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_action
public import Mathlib.CategoryTheory.Adjunction.Unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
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


/-- After taking the direct image over the base, the action obtained by
adjunction is restriction along the curve automorphism followed by the coefficient map. -/
theorem bigJFixed_push_action {M U Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M)
    (F : StackInGroupoids.Hom U Y) (k : StackInGroupoids.Hom U U)
    (c : Cell(U,M; π,k.vcomp π))
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶
      (dmStackDerivedPullback F hY hU).obj Z) :
    let e := dmEtaleDerivedTwoMorphism hM hU c ≪≫ dmDerivedPullbackCompIso π k hM hU hU
    let p := (((adj(π,hM,hU)).comp (adj(k,hU,hU))).ofNatIsoLeft e.symm).rightAdjointUniq
      (adj(π,hM,hU))
    (R*(π,hM,hU)).map (bigJFixed_piece_action hU hY F k ε Z χ) ≫
        p.hom.app ((dmStackDerivedPullback F hY hU).obj Z) =
      mapRestriction hM hU hU hY π F k c ε Z ≫ (R*(π,hM,hU)).map χ := by
  intro e p
  let a := dmStackDerivedPullback π hM hU
  let b := dmStackDerivedPullback k hU hU
  let A : a ⊣ R*(π,hM,hU) := adj(π,hM,hU)
  let B : b ⊣ R*(k,hU,hU) := adj(k,hU,hU)
  let X := (dmStackDerivedPullback F hY hU).obj Z
  let f : b.obj X ⟶ X := (dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ
  let v := B.homEquiv _ _ f
  have hv : b.map v ≫ B.counit.app X = f := (B.homEquiv _ _).symm_apply_apply _
  have hp : a.map (p.hom.app X) ≫ A.counit.app X =
      e.hom.app _ ≫ b.map (A.counit.app ((R*(k,hU,hU)).obj X)) ≫ B.counit.app X := by
    rw [← A.comp_counit_app B X]
    exact Adjunction.rightAdjointUniq_hom_app_counit _ A X
  rw [bigJFixed_piece_action_eq, mapRestriction_eq, mapEvaluation_eq]
  erw [← A.homEquiv_naturality_right]
  apply (A.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply,Adjunction.homEquiv_naturality_left_symm]
  change a.map ((R*(π,hM,hU)).map v) ≫ (a.map (p.hom.app X) ≫ A.counit.app X) = _
  erw [hp,← Category.assoc,e.hom.naturality ((R*(π,hM,hU)).map v),Functor.comp_map,
    Category.assoc,← Category.assoc (b.map _),← b.map_comp,A.counit_naturality v,
    b.map_comp,Category.assoc (b.map (A.counit.app X)),hv]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
