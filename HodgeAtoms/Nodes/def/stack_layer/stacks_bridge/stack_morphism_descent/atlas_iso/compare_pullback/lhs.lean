module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Left-hand reduction for `atlasComparePullback`: for `εc` an isomorphism from the atlas
image of `cs` to the pullback along `e` of the atlas image of `s`, the pullback along `f` of
the identity-naturality sandwich around `εc` and the inverse atlas naturality at `e` at `s`
equals the direct pullback of `εc` followed by the inverse atlas naturality at `e` at `s` and
at `f`, up to the stated point transports. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback.lhs"]
theorem atlasComparePullbackLhs {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T V W : Scheme.{u}} (e : V ⟶ T) (f : W ⟶ V) (s : T ⟶ A.U) (cs : V ⟶ A.U)
    (εc : (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) :
    (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩)).hom) ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map εc.hom) ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) =
    (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) := by
  have hcs : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩)).hom =
      (A.map.app (.mk (op V))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩)) ≫
      ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
        ((A.map.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩))) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_hom_app A.map (.mk (op V)) _
  have hqe : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv =
      ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
        ((A.map.app (.mk (op V))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫
      (A.map.app (.mk (op V))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_inv_app A.map (.mk (op V)) _
  have hfcs : (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩)) = 𝟙 _ :=
    Discrete.hom_eq
  have hfqe : (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) = 𝟙 _ :=
    Discrete.hom_eq
  have hsandwich : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩)).hom ≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map εc.hom ≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv =
    εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv := by
    have hnat : (εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) ≫
        ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) =
      ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩))) ≫
        (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
          (εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) :=
    ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans).naturality
      (εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv)
    have hmid : ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩))) ≫
        ((𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map εc.hom ≫
        (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv ≫
        ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
          ((A.map.app (.mk (op V))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) =
      εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv := by
      calc ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩))) ≫
          ((𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map εc.hom ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
            ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv ≫
          ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))))
        = ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩))) ≫
          ((𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map
            (εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) ≫
          ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) := by
            simp only [CategoryTheory.Functor.map_comp]
            erw [CategoryTheory.Category.assoc]
        _ = (εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv) ≫
          (((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫
          ((𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) := by
            conv_lhs => erw [← CategoryTheory.Category.assoc]
            erw [← hnat]
            erw [CategoryTheory.Category.assoc]
            rfl
        _ = εc.hom ≫ ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv := by
            rw [Cat.Hom.inv_hom_id_toNatTrans_app]
            erw [Category.comp_id]
    rw [hcs, hqe, hfcs, hfqe]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    exact hmid
  conv_lhs => repeat erw [← CategoryTheory.Category.assoc]
  erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, hsandwich,
    CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
  rfl
end HodgeAtoms.Stack.StacksBridge
