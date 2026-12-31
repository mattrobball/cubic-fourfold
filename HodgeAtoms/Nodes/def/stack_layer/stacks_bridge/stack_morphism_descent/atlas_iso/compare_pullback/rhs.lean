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

/-- Right-hand reduction for `atlasComparePullback`: the direct pullback of `εc`
followed by the inverse composition constraint of `X` along `f` after `e`, followed by
the inverse identity constraint of `X` at the identity of `W`, at the atlas image of `s`,
the pullback of the inverse atlas naturality at the composite, and the inverse atlas
naturality at the identity of `W`, equals the pullback of `εc` followed by the inverse
atlas naturality at `e` and at `f`, up to the stated point transports. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback.rhs"]
theorem atlasComparePullbackRhs {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    {T V W : Scheme.{u}} (e : V ⟶ T) (f : W ⟶ V) (s : T ⟶ A.U) (cs : V ⟶ A.U)
    (εc : (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs⟩⟩) ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) :
    (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
          ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm).hom ≫
      (((𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))) =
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
  let pts : ((schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) :=
    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
  show (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            pts)).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
          ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              pts))).symm).hom ≫
      (((𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
          pts).inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          pts)).inv) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))) =
    (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
          pts).inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          pts)).inv ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm)
  have h_id : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          pts)).inv =
      ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).hom.toNatTrans.app
        ((A.map.app (.mk (op W))).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            pts))) ≫
      (A.map.app (.mk (op W))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            pts)) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_inv_app A.map (.mk (op W)) _
  have h_fe : ((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
        pts).inv =
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl).hom.toNatTrans.app
          ((A.map.app (.mk (op T))).toFunctor.obj
            pts) ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
          pts).inv) ≫
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
          pts)).inv) ≫
      (A.map.app (.mk (op W))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
          pts) :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp'_inv_app A.map
      e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl _
  have hκ : (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)).app
        ((A.map.app (.mk (op T))).toFunctor.obj
          pts)).symm ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
        ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            pts))).symm).hom =
    (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
        ((A.map.app (.mk (op T))).toFunctor.obj
          pts) ≫
    (𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            pts)) := by
    simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom,
      CategoryTheory.Iso.app_inv, CategoryTheory.Cat.Hom.toNatIso_inv]
  have h_qcomp : (((schemeStack A.U).toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
        (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
      pts) =
    eqToHom (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
        ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
      HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm :=
    Discrete.hom_eq
  have h_qid : (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
      (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
        pts)) =
    eqToHom (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
        (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
      HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm :=
    Discrete.hom_eq
  have hmap1 : (A.map.app (.mk (op W))).toFunctor.map
      (eqToHom (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      ((show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm)) :=
    CategoryTheory.eqToHom_map _ _
  have hmap2 : (A.map.app (.mk (op W))).toFunctor.map
      (eqToHom (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      ((show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm)) :=
    CategoryTheory.eqToHom_map _ _
  have htrans1 : eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        ((show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm)) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (((show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm).trans
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))) :=
    CategoryTheory.eqToHom_trans _ _
  have htrans2 : eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        ((show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm)) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (((show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm).trans
          (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (((show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm).trans
        (((show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))).symm).trans
          (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))))) :=
    CategoryTheory.eqToHom_trans _ _
  have hseg : (A.map.app (.mk (op W))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
          pts) ≫
      (A.map.app (.mk (op W))).toFunctor.map
        (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            pts)) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
        ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) := by
    exact (congrArg₂
      (fun x y => x ≫ y ≫ eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))))
      (congrArg ((A.map.app (.mk (op W))).toFunctor.map) h_qcomp)
      (congrArg ((A.map.app (.mk (op W))).toFunctor.map) h_qid)).trans
      ((congrArg₂
        (fun x y => x ≫ y ≫ eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
          (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))))
        hmap1 hmap2).trans
        ((congrArg
          (fun y => eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
              ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
              HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) ≫ y)
          htrans1).trans (htrans2.trans rfl)))
  have hnatfe : ∀ {S : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (h : ((A.map.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          pts)) ⟶ S),
      (𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
            pts).inv) ≫
        (((𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).hom.toNatTrans.app
          ((A.map.app (.mk (op W))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              pts))) ≫ h) =
      ((𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).hom.toNatTrans.app
        ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            pts))) ≫
        ((((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
            pts).inv) ≫ h) := by
    intro S h
    exact (𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).hom.toNatTrans.naturality_assoc
      (((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
        pts).inv) h
  have hmid :
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
        (((𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
            ((A.map.app (.mk (op T))).toFunctor.obj
              pts) ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
            ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                pts))) ≫
        (((𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app
              pts).inv) ≫
          (((𝒳.X.toSchPseudofunctor.mapId (.mk (op W))).hom.toNatTrans.app
              ((A.map.app (.mk (op W))).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                  pts))) ≫
            (A.map.app (.mk (op W))).toFunctor.map
              (((schemeStack A.U).toSchPseudofunctor.mapId (.mk (op W))).inv.toNatTrans.app
                (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                  pts)))) ≫
        eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
          (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
            (((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s)))))) =
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app
            pts).inv) ≫
        (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
          (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
            pts)).inv) ≫
        eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
          (show ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
            HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) := by
    simp (config := { zeta := false, zetaDelta := false }) only
      [CategoryTheory.Category.assoc]
    erw [hnatfe]
    simp (config := { zeta := false, zetaDelta := false }) only
      [CategoryTheory.Category.assoc, h_fe, hseg]
    exact congrArg
      (fun y => (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫ y)
      ((congrArg
        (fun y => (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc rfl).inv.toNatTrans.app
          ((A.map.app (.mk (op T))).toFunctor.obj pts) ≫ y)
        (CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app_assoc
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))
          ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj pts)) _)).trans
        (CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app_assoc
          (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)
          ((A.map.app (.mk (op T))).toFunctor.obj pts) _))
  erw [h_id, hκ]
  exact hmid

end HodgeAtoms.Stack.StacksBridge
