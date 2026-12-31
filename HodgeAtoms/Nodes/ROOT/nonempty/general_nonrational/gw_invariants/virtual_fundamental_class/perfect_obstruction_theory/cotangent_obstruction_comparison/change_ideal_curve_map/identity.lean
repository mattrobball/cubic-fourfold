module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_map_unique

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- On a fixed space model, base change along the identity with its canonical
comparison cell induces the identity of the model. -/
theorem twoFibreBaseChangeAlongId
    {E K : StackInGroupoids.{u}} (f : StackInGroupoids.Hom E K)
    {T : Scheme.{u}} (g : StackInGroupoids.Hom (schemeStack T) K)
    {X : AlgSpace.{u}} (p : X ⟶ AlgSpace.ofScheme.obj T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f g))
    (er : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor
      (twoFibreProductStack f g).toSchPseudofunctor) (hr : r = er.hom)
    (ep : Cell(ofAlgSpace X, schemeStack T; r.vcomp (TauCeti.Stack.twoFiberProduct.snd f g), algebraicSpaceStackMap p))
    (c : X ⟶ X) (w : c ≫ p = p ≫ AlgSpace.ofScheme.map (𝟙 T))
    (bc : isTwoFibreProductBaseChangeMap f g g (𝟙 T)
      (eqToIso (congrArg (fun s => s.vcomp g) schemeStackMap_id_eq) ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g)
      p p r r ep ep c w) : c = 𝟙 X := by
  rw [isTwoFibreProductBaseChangeMap_iff] at bc
  let s := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} f g
  let t := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f g
  let cS := algebraicSpaceStackMap c
  let d : Cell(ofAlgSpace X, schemeStack T;
      cS.vcomp (r.vcomp t), (r.vcomp t).vcomp (schemeStackMap (𝟙 T))) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS ep ≪≫
      algebraicSpaceStackMapCompIso c p ≪≫ eqToIso (congrArg algebraicSpaceStackMap w) ≪≫
      (algebraicSpaceStackMapCompIso p (AlgSpace.ofScheme.map (𝟙 T))).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep.symm (schemeStackMap (𝟙 T))
  obtain ⟨e, h⟩ := bc
  let unit : Cell(ofAlgSpace X, ofAlgSpace X; algebraicSpaceStackMap (𝟙 X), Pseudofunctor.StrongTrans.id (ofAlgSpace X).toSchPseudofunctor) :=
    Pseudofunctor.ofPresheafMapId X.obj
  exact twoFibreProductSpaceMap_eq_of_proj_iso f g r er hr
    (u := c) (v := 𝟙 X) (L₁ := cS.vcomp r) (L₂ := r)
    (Iso.refl _) (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) unit r ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{u}) r)
    (Pseudofunctor.StrongTrans.associator cS r s ≪≫ e)
    (Pseudofunctor.StrongTrans.associator cS r t ≪≫ d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r.vcomp t)
      (eqToIso schemeStackMap_id_eq) ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (r.vcomp t))
    (identityBaseChangeProjectionCoherence (B := SchPseudofunctor.{u}) cS r s t f g
      (twoFibreProductComm f g) (schemeStackMap (𝟙 T)) schemeStackMap_id_eq e d h)

end HodgeAtoms.Stack
