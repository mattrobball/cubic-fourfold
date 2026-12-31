module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling back a morphism `t : h_U ⟶ X` from the stack of a scheme `U` to a stack in groupoids
`X` along a scheme morphism `a : W ⟶ U` computes `StackPoints.ofScheme` by precomposition with
`a`. -/
@[blueprint "stack_point_of_scheme_precomp"]
theorem StackPoints.ofScheme_precomp {X : StackInGroupoids.{u}} {U W : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X) (a : W ⟶ U) (w : W) :
    StackPoints.ofScheme
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map a)).vcomp t) w =
      StackPoints.ofScheme t (a w) := by
  refine Quot.sound ⟨Spec (W.residueField w),
    ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, Spec.map (a.residueFieldMap w), ⟨?_⟩⟩
  have hcomm : W.fromSpecResidueField w ≫ a =
      Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w) := by
    simp
  let F := X.toSchPseudofunctor
  let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
  let aW : (schemeStack U).toSchPseudofunctor.obj (.mk (op W)) := ⟨⟨a⟩⟩
  let e0 : ((F.map (𝟙 (Spec (W.residueField w))).op.toLoc).toFunctor.obj
      ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
        ((t.app (.mk (op W))).toFunctor.obj ⟨⟨𝟙 W ≫ a⟩⟩))) ≅
      ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
        ((t.app (.mk (op W))).toFunctor.obj aW)) :=
    (Cat.Hom.toNatIso (F.mapId (.mk (op (Spec (W.residueField w)))))).app _ ≪≫
      (F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
        ((t.app (.mk (op W))).toFunctor.mapIso (eqToIso (by dsimp [aW]; rw [Category.id_comp])))
  let e1 : ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
        ((t.app (.mk (op W))).toFunctor.obj aW)) ≅
      ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
        ((F.map a.op.toLoc).toFunctor.obj ((t.app (.mk (op U))).toFunctor.obj idU))) :=
    (F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
      ((t.app (.mk (op W))).toFunctor.mapIso (eqToIso (by
          change aW = ⟨⟨a ≫ 𝟙 U⟩⟩; dsimp [aW]; rw [Category.comp_id])) ≪≫
        (Cat.Hom.toNatIso (t.naturality a.op.toLoc)).app idU)
  let e2 : ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
        ((F.map a.op.toLoc).toFunctor.obj ((t.app (.mk (op U))).toFunctor.obj idU))) ≅
      ((F.map (W.fromSpecResidueField w ≫ a).op.toLoc).toFunctor.obj
        ((t.app (.mk (op U))).toFunctor.obj idU)) :=
    (Cat.Hom.toNatIso (F.mapComp a.op.toLoc (W.fromSpecResidueField w).op.toLoc)).symm.app _
  let e3 : ((F.map (W.fromSpecResidueField w ≫ a).op.toLoc).toFunctor.obj
        ((t.app (.mk (op U))).toFunctor.obj idU)) ≅
      ((F.map (Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
        ((t.app (.mk (op U))).toFunctor.obj idU)) :=
    eqToIso (by rw [hcomm])
  let e4 : ((F.map (Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
        ((t.app (.mk (op U))).toFunctor.obj idU)) ≅
      ((F.map (Spec.map (a.residueFieldMap w)).op.toLoc).toFunctor.obj
        ((F.map (U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
          ((t.app (.mk (op U))).toFunctor.obj idU))) :=
    (Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField (a w)).op.toLoc
      (Spec.map (a.residueFieldMap w)).op.toLoc)).app _
  exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4

end HodgeAtoms.Stack
