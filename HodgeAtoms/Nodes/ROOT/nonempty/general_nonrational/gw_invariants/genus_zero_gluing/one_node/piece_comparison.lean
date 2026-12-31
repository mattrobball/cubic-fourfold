module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api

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

theorem piecePullbackSection (π : StackInGroupoids.Hom U M)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    (s : StackInGroupoids.Hom M P)
    (cs : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp ϖ))
    (z : StackInGroupoids.Hom M U) (n : Cell(M, U; z, s.vcomp l))
    (κ : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, z.vcomp π))
    (hκ : κ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π =
      cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm) (W : D[M]) :
    ((dmDerivedPullbackIdentityIso M hM).symm ≪≫ dmEtaleDerivedTwoMorphism hM hM κ ≪≫
      dmDerivedPullbackCompIso π z hM hU hM).hom.app W ≫
      (dmEtaleDerivedTwoMorphism hU hM n ≪≫ dmDerivedPullbackCompIso l s hU hP hM).hom.app
        ((dmStackDerivedPullback π hM hU).obj W) =
    ((dmDerivedPullbackIdentityIso M hM).symm ≪≫ dmEtaleDerivedTwoMorphism hM hM cs ≪≫
      dmDerivedPullbackCompIso ϖ s hM hP hM).hom.app W ≫
      (dmStackDerivedPullback s hP hM).map
        ((dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP).hom.app W) := by
  have eq : κ ≪≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s l π) =
      cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c := by
    rw [← Iso.trans_assoc, hκ, Iso.trans_assoc, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hc := piecePullbackComp hM hU hP hM π l s z n W
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Functor.map_comp] at hc ⊢
  erw [← hc, ← Category.assoc ((dmEtaleDerivedTwoMorphism hM hM κ).hom.app W),
    ← dmEtaleDerivedTwoMorphism_trans_app, eq, dmEtaleDerivedTwoMorphism_trans_app, Category.assoc,
    ← Category.assoc ((dmEtaleDerivedTwoMorphism hM hM (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c)).hom.app W),
    dmDerivedPullbackCompIso_whiskerLeft_app hM hP hM s c W, Category.assoc]

theorem piecePullbackValue (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {G : StackInGroupoids.Hom P Y}
    (ε : Cell(P, Y; l.vcomp F, G)) (s : StackInGroupoids.Hom M P)
    {v : StackInGroupoids.Hom M Y} (e : Cell(M, Y; s.vcomp G, v)) (z : StackInGroupoids.Hom M U)
    (n : Cell(M, U; z, s.vcomp l))
    (θ : Cell(M, Y; z.vcomp F, v))
    (hθ : θ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ e) (Z : D[Y]) :
    (dmEtaleDerivedTwoMorphism hU hM n ≪≫ dmDerivedPullbackCompIso l s hU hP hM).hom.app
        ((dmStackDerivedPullback F hY hU).obj Z) ≫
      (dmStackDerivedPullback s hP hM).map ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫
        (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) ≫
      (dmDerivedPullbackCompIso G s hY hP hM).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hM e).hom.app Z =
    (dmDerivedPullbackCompIso F z hY hU hM).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hM θ).hom.app Z := by
  rw [← cancel_epi ((dmDerivedPullbackCompIso F z hY hU hM).hom.app Z)]
  have hc := piecePullbackComp hM hU hP hY F l s z n Z
  have hw : (dmEtaleDerivedTwoMorphism hY hM (Bicategory.whiskerLeftIso
      (B := SchPseudofunctor.{0}) s ε)).hom.app Z ≫ (dmDerivedPullbackCompIso G s hY hP hM).hom.app Z =
      (dmDerivedPullbackCompIso (l.vcomp F) s hY hP hM).hom.app Z ≫
        (dmStackDerivedPullback s hP hM).map ((dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z) :=
    dmDerivedPullbackCompIso_whiskerLeft_app hY hP hM s ε Z
  rw [← Category.assoc, ← hc, Iso.hom_inv_id_app_assoc, hθ]
  simp only [dmEtaleDerivedTwoMorphism_trans_app, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((dmStackDerivedPullback s hP hM).map _), ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((dmDerivedPullbackCompIso (l.vcomp F) s hY hP hM).hom.app Z), ← hw,
    Category.assoc, Iso.hom_inv_id_app_assoc]

/-- **One piece of a family of maps.** Let the curves `U ⟶ M` contain a piece `P` with a section `s`,
which is the section `z` of `U`. Restriction to `P` and value at `s` are the derived direct images of
restriction from `U` to `P` and of a map between derived direct images on `U`, which carries the
restriction to `P` to the restriction to `z`. -/
theorem exists_piece_comparison (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (s : StackInGroupoids.Hom M P)
    (cs : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp ϖ))
    {v : StackInGroupoids.Hom M Y} (e : Cell(M, Y; s.vcomp G, v)) (z : StackInGroupoids.Hom M U)
    (n : Cell(M, U; z, s.vcomp l))
    (κ : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, z.vcomp π))
    (hκ : κ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π =
      cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
    (θ : Cell(M, Y; z.vcomp F, v))
    (hθ : θ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ e) (Z : D[Y]) :
    ∃ (k : (R*(π,hM,hU)).obj ((R*(l,hU,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z)) ≅
        (R*(ϖ,hM,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z))
      (ζ : (R*(l,hU,hP)).obj ((dmStackDerivedPullback G hY hP).obj Z) ⟶
        (R*(z,hU,hM)).obj ((dmStackDerivedPullback v hY hM).obj Z)),
      pieceUnit hU hP hY F l ε Z ≫ ζ = pieceUnit hU hM hY F z θ Z ∧
      (R*(π,hM,hU)).map (pieceUnit hU hP hY F l ε Z) ≫ k.hom =
        mapRestriction hM hU hP hY π F l c ε Z ∧
      (R*(π,hM,hU)).map ζ ≫ sectionValue hM hU π z κ _ =
        k.hom ≫ mapValue hM hP hY ϖ G s cs e Z := by
  obtain ⟨k,ζ,hζ,hk,he⟩ := exists_adjoint_comparison
    (adj(π,hM,hU)) (adj(z,hU,hM)) (adj(l,hU,hP)) (adj(ϖ,hM,hP))
    (s := dmStackDerivedPullback s hP hM)
    (dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP)
    (dmEtaleDerivedTwoMorphism hU hM n ≪≫ dmDerivedPullbackCompIso l s hU hP hM)
    ((dmDerivedPullbackIdentityIso M hM).symm ≪≫ dmEtaleDerivedTwoMorphism hM hM κ ≪≫
      dmDerivedPullbackCompIso π z hM hU hM)
    ((dmDerivedPullbackIdentityIso M hM).symm ≪≫ dmEtaleDerivedTwoMorphism hM hM cs ≪≫
      dmDerivedPullbackCompIso ϖ s hM hP hM)
    (piecePullbackSection hM hU hP π l c s cs z n κ hκ)
    ((dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z)
    ((dmDerivedPullbackCompIso G s hY hP hM).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hM e).hom.app Z)
  refine ⟨k,ζ,?_,?_,?_⟩
  · rw [pieceUnit_eq, pieceUnit_eq]
    erw [piecePullbackValue hM hU hP hY F l ε s e z n θ hθ Z] at hζ
    exact hζ
  · rw [pieceUnit_eq, mapRestriction_eq, mapEvaluation_eq]
    exact hk
  · rw [sectionValue_eq, mapValue_eq, mapEvaluation_eq]
    simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc] at he ⊢
    exact he

end
end HodgeAtoms.Stack
