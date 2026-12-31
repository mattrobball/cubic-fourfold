module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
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

private theorem bigJFixed_piece_retract {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {K J : C ⥤ C} (b : K ⊣ J) {H : D ⥤ D} (u : K ⋙ L ≅ L ⋙ H)
    {A : C} {B : D} (i : L.obj A ≅ B) (x : A ⟶ J.obj A) :
    let f := a.homEquiv A B i.hom
    ∃ y : R.obj B ⟶ J.obj (R.obj B), f ≫ y = x ≫ J.map f := by
  intro f
  have h : L.map f ≫ a.counit.app B = i.hom := (a.homEquiv A B).symm_apply_apply _
  let g := u.hom.app (R.obj B) ≫ H.map (a.counit.app B ≫ i.inv) ≫ u.inv.app A
  have hg : (K ⋙ L).map f ≫ g = 𝟙 _ := by
    unfold g
    rw [← Category.assoc, u.hom.naturality, Category.assoc, Functor.comp_map L H,
      ← Category.assoc (H.map _), ← H.map_comp, ← Category.assoc (L.map f), h,
      Iso.hom_inv_id, H.map_id, Category.id_comp, Iso.hom_inv_id_app]
  let e := b.comp a
  let t := (e.homEquiv A B).symm (x ≫ J.map f)
  refine ⟨e.homEquiv _ _ (g ≫ t), ?_⟩
  rw [← e.homEquiv_naturality_left, ← Category.assoc, hg, Category.id_comp]
  exact (e.homEquiv A B).apply_symm_apply _

/-- Restriction to an invariant piece admits a compatible action on its
direct image, for any coefficient action on the ambient curve. -/
theorem bigJFixed_piece_restriction {U P Y : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (F : StackInGroupoids.Hom U Y) (l : StackInGroupoids.Hom P U)
    {F' : StackInGroupoids.Hom P Y} (η : Cell(P,Y; l.vcomp F,F'))
    (k : StackInGroupoids.Hom U U) (k' : StackInGroupoids.Hom P P)
    (κ : Cell(P,U; l.vcomp k,k'.vcomp l))
    (Z : D[Y]) (x : (dmStackDerivedPullback F hY hU).obj Z ⟶
      (R*(k,hU,hU)).obj ((dmStackDerivedPullback F hY hU).obj Z)) :
    let B := (R*(l,hU,hP)).obj ((dmStackDerivedPullback F' hY hP).obj Z)
    ∃ y : B ⟶ (R*(k,hU,hU)).obj B,
      pieceUnit hU hP hY F l η Z ≫ y = x ≫ (R*(k,hU,hU)).map (pieceUnit hU hP hY F l η Z) := by
  intro B
  rw [pieceUnit_eq]
  exact bigJFixed_piece_retract (adj(l,hU,hP)) (adj(k,hU,hU))
    ((dmDerivedPullbackCompIso k l hU hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hU hP κ ≪≫
      dmDerivedPullbackCompIso l k' hU hP hP)
    (((dmDerivedPullbackCompIso F l hY hU hP).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP η).app Z) x
end HodgeAtoms.Stack
