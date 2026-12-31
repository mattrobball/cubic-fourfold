module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback.lhs
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback.rhs

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Pullback of the comparison isomorphism for the identity lift along a map into the
chosen cover: the atlas-naturality transport of `atlasCompareIso` at `(𝟙 _)` equals the
comparison isomorphism for the composite, up to the stated point transports. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.compare_pullback"]
theorem atlasComparePullback {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (cov : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ T)
    (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      cov x ⟶ A.U)
    (cε : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (A.map.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)
    {T : Scheme.{u}} (s : T ⟶ A.U)
    {W : Scheme.{u}} (f : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) :
    (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                  (show ULift.{u + 1} (Discrete ((cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ⟶ A.U)) from ⟨⟨cs ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))⟩⟩)) ≪≫
                (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) (𝟙 (cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) (𝟙 (cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) (Iso.refl _)) ≪≫
                ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
                  (((schemeStack A.U).toSchPseudofunctor.map (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm) ≪≫
              eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (HodgeAtoms.Stack.pt_injective (Category.assoc f (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) s)).symm) =
              (atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
                ((Cat.Hom.toNatIso (A.map.naturality (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
                f (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc f.op.toLoc (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) ≪≫
              eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) := by
  let pts : ULift.{u + 1} (Discrete (T ⟶ A.U)) :=
    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
  let x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)) :=
    (A.map.app (.mk (op T))).toFunctor.obj pts
  let V : Scheme.{u} := cov x
  let e : V ⟶ T := ce x
  let εc := cε x
  let a_e := (Cat.Hom.toNatIso (A.map.naturality e.op.toLoc)).app pts
  let a_fe := (Cat.Hom.toNatIso (A.map.naturality (f ≫ e).op.toLoc)).app pts
  let κ := ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)).app x).symm ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
        ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj x)).symm
  set compare_e := atlasCompareIso A εc a_e (𝟙 V) (𝟙 V) (Iso.refl _) with hcompare_e_def
  set compare_fe := atlasCompareIso A εc a_fe f (𝟙 W) κ with hcompare_fe_def
  let cspt : ULift.{u + 1} (Discrete (V ⟶ A.U)) :=
    (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨cs x⟩⟩)
  let Qepts := ((schemeStack A.U).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj pts
  let Qfepts := ((schemeStack A.U).toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj pts
  show (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app cspt) ≪≫
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso compare_e ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app Qepts).symm) ≪≫
      eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) =
    compare_fe ≪≫
      eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj Qfepts =
            Qfepts from HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))
  have hcompare_e : compare_e =
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app cspt) ≪≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso εc ≪≫
      Iso.refl _ ≪≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso a_e.symm ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app Qepts).symm :=
    atlasCompareIso_eq A εc a_e (𝟙 V) (𝟙 V) (Iso.refl _)
  have hcompare_fe : compare_fe =
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app cspt) ≪≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso εc ≪≫
      κ ≪≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.mapIso a_fe.symm ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app Qfepts).symm :=
    atlasCompareIso_eq A εc a_fe f (𝟙 W) κ
  apply Iso.ext
  rw [hcompare_e, hcompare_fe]
  have hκ : κ = ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
        e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc rfl)).app x).symm ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
        ((𝒳.X.toSchPseudofunctor.map (f ≫ e).op.toLoc).toFunctor.obj x)).symm := rfl
  show (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app cspt).hom ≫
      ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app cspt).hom ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map εc.hom ≫
          𝟙 _ ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map a_e.inv ≫
          ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app Qepts).inv) ≫
      ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app Qepts).inv)) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (HodgeAtoms.Stack.pt_injective (Category.assoc f e s)).symm) =
    (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app cspt).hom ≫
      (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map εc.hom ≫
      κ.hom ≫
      (𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.map a_fe.inv ≫
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app Qfepts).inv) ≫
      eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj Qfepts =
            Qfepts from HodgeAtoms.Stack.pt_injective (Category.id_comp ((f ≫ e) ≫ s))))
  simp only [Category.assoc]
  rw [cancel_epi ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app cspt).hom]
  erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    CategoryTheory.Functor.map_id, Category.id_comp]
  conv_lhs => repeat erw [Category.assoc]
  exact (atlasComparePullbackLhs A e f s (cs x) εc).trans
    (atlasComparePullbackRhs A e f s (cs x) εc).symm

end HodgeAtoms.Stack.StacksBridge
