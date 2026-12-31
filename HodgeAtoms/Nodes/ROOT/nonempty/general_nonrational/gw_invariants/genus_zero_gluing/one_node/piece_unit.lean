module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.adjoint_pieces

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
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

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

section
variable {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
  (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)

/-- Restriction from `U` to a piece `l : P ⟶ U`: the map from `F^* Z` on `U` to the derived direct image
of its restriction to `P`. -/
def pieceUnit (F : StackInGroupoids.Hom U Y) (l : StackInGroupoids.Hom P U)
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    (dmStackDerivedPullback F hY hU).obj Z ⟶
      (R*(l,hU,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z) :=
  (adj(l,hU,hP)).homEquiv _ _
    ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z)

/-- Restriction to a piece corresponds by adjunction to the comparison of the two pullbacks. -/
theorem pieceUnit_eq (F : StackInGroupoids.Hom U Y) (l : StackInGroupoids.Hom P U)
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    pieceUnit hU hP hY F l ε Z = (adj(l,hU,hP)).homEquiv _ _
      ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) := by
  unfold pieceUnit
  rfl

/-- The derived direct image along `π` of a complex on a section `z` is that complex. -/
def sectionValue (π : StackInGroupoids.Hom U M) (z : StackInGroupoids.Hom M U)
    (κ : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, z.vcomp π)) (W : D[M]) :
    (R*(π,hM,hU)).obj ((R*(z,hU,hM)).obj W) ⟶ W :=
  (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫
    (dmEtaleDerivedTwoMorphism hM hM κ ≪≫ dmDerivedPullbackCompIso π z hM hU hM).hom.app _ ≫
      (dmStackDerivedPullback z hU hM).map ((adj(π,hM,hU)).counit.app _) ≫ (adj(z,hU,hM)).counit.app W

/-- The value map on a section is an isomorphism. -/
theorem sectionValue_isIso (π : StackInGroupoids.Hom U M) (z : StackInGroupoids.Hom M U)
    (κ : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, z.vcomp π)) (W : D[M]) :
    IsIso (sectionValue hM hU π z κ W) := by
  have h := isIso_adjoint_value (adj(π,hM,hU)) (adj(z,hU,hM))
    ((dmDerivedPullbackIdentityIso M hM).symm ≪≫ dmEtaleDerivedTwoMorphism hM hM κ ≪≫
      dmDerivedPullbackCompIso π z hM hU hM) W
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] at h
  unfold sectionValue
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  exact h

theorem piecePullbackComp (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (s : StackInGroupoids.Hom M P)
    (z : StackInGroupoids.Hom M U) (n : Cell(M, U; z, s.vcomp l)) (Z : D[Y]) :
    (dmEtaleDerivedTwoMorphism hY hM (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s l F)).hom.app Z ≫
      (dmDerivedPullbackCompIso (l.vcomp F) s hY hP hM).hom.app Z ≫
      (dmStackDerivedPullback s hP hM).map ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z) =
    (dmDerivedPullbackCompIso F z hY hU hM).hom.app Z ≫
      (dmEtaleDerivedTwoMorphism hU hM n ≪≫ dmDerivedPullbackCompIso l s hU hP hM).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) := by
  erw [dmEtaleDerivedTwoMorphism_trans_app, Category.assoc,
    dmDerivedPullbackCompIso_assoc_app hY hU hP hM F l s Z, ← Category.assoc,
    dmDerivedPullbackCompIso_whiskerRight_app hY hU hM F n Z, Category.assoc]
  rfl

end

end HodgeAtoms.Stack
