module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.beta_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The compare-isomorphism naturality step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.modification_nat`:
the compare isomorphism at the pulled-back atlas point, routed through the
pullback along `f`, equals the direct compare isomorphism followed by the
transport along the total point equality. -/
theorem atlasDescentModification_nat_cmp_aux {S : Scheme.{u}} {𝒳 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (cov : ∀ ⦃T : Scheme.{u}⦄, 𝒳.X.toSchPseudofunctor.obj (.mk (op T)) → Scheme.{u})
    (ce : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))), cov x ⟶ T)
    (cs : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))), cov x ⟶ A.U)
    (cε : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (A.map.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj x)
    {T' T W : Scheme.{u}} (f : T' ⟶ T) (s : T ⟶ A.U)
    (eA : ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) ≅ ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))
    (πa : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) (πp : W ⟶ cov ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) (πx : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
    (hW : (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫ f = πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
    (hW' : πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) = πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))
    (hptTot : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
    (hAnatInvHom : ∀ {V : Scheme.{u}}
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V)))
      (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj pt =
        pt),
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).inv =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj pt)).hom ≫
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt.symm))
    (hMapIdConjHom : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ⟶ Y₂),
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app Y₁ ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₂ =
        φ)
    (hAfgSymm' : ((Cat.Hom.toNatIso (A.map.naturality
          ((πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫ f).op.toLoc)).app
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))).symm =
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
        (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc ((πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫ f).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) ≪≫
    ((𝒳.X.toSchPseudofunctor.map (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc).toFunctor.mapIso eA).symm ≪≫
    ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc)).app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).symm ≪≫
    (eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫ f).op.toLoc).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) f s)))).symm )
    (hATrans : ∀ {W Tt : Scheme.{u}} {r₁ r₂ : W ⟶ Tt} (h : r₁ = r₂)
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op Tt))),
      ((Cat.Hom.toNatIso (A.map.naturality r₁.op.toLoc)).app pt) =
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
          (congrArg (fun t : W ⟶ Tt =>
            ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj pt) h)) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality r₂.op.toLoc)).app pt) ≪≫
        eqToIso (congrArg (fun t : W ⟶ Tt =>
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op Tt))).toFunctor.obj pt)) h.symm)) :
    atlasCompareIso A (cε ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))
        ((Cat.Hom.toNatIso (A.map.naturality
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
        πp (𝟙 W)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc πp.op.toLoc (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).op.toLoc ((πa ≫ ce ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) =
      atlasCompareIso A
          (cε ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))
          ((Cat.Hom.toNatIso (A.map.naturality
              (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))
          πp (𝟙 W)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc
              πp.op.toLoc
              (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T'))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map
                  (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj
                  ((A.map.app (.mk (op T'))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))).symm) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot) := by
  let x := ((A.map.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
  let xa := (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
  let x' := ((A.map.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))
  have hx : x = ((A.map.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := rfl
  have hxa : xa = (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x := rfl
  have hx' : x' = ((A.map.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) := rfl
  have ha : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc).toFunctor.obj
          (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) =
      ((schemeStack A.U).toSchPseudofunctor.map
        (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
          (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc).toFunctor.obj
        (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))) :=
    HodgeAtoms.Stack.pt_injective (Category.id_comp
      ((πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
        (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))) ≫ (f ≫ s)))
  have hb : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc).toFunctor.obj
          (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) =
      ((schemeStack A.U).toSchPseudofunctor.map
        (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
          (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc).toFunctor.obj
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) :=
    HodgeAtoms.Stack.pt_injective (Category.id_comp
      ((πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) ≫ s))
  have hAbsorb : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ≅ Y₂),
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso φ ≪≫
          ((Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₂) =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁) ≪≫ φ := by
    intro V Y₁ Y₂ φ
    apply Iso.ext
    show (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ.hom ≫
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₂ =
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₁ ≫ φ.hom
    have hcancel : (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₁ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app Y₁ = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
      rfl
    have h2 := congrArg (fun z => (𝒳.X.toSchPseudofunctor.mapId
      (.mk (op V))).hom.toNatTrans.app Y₁ ≫ z) (hMapIdConjHom φ.hom)
    rw [← Category.assoc, hcancel, Category.id_comp] at h2
    exact h2
  have hAbsorbAssoc : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ Z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ≅ Y₂) (f : Y₂ ≅ Z₂),
      (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso φ ≪≫
          ((Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₂) ≪≫ f =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁) ≪≫ φ ≪≫ f := by
    intro V Y₁ Y₂ Z₂ φ f
    exact ((Iso.trans_assoc _ _ _).symm.trans
      (congrArg (· ≪≫ f) (hAbsorb φ))).trans (Iso.trans_assoc _ _ _)
  have hRHStail : (𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.mapIso
        (((Cat.Hom.toNatIso (A.map.naturality
          ((ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫
            πp.op.toLoc))).app
          (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))).symm) ≪≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
          ((A.map.app (.mk (op W))).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map
              (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc).toFunctor.obj
              (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))))) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) ha.symm)) ≪≫
      eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot) =
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
        ((𝒳.X.toSchPseudofunctor.map
          ((ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫
            πp.op.toLoc)).toFunctor.obj
          ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))))) ≪≫
      (((Cat.Hom.toNatIso (A.map.naturality
          ((ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫
            πp.op.toLoc))).app
          (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))).symm) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) ha.symm) ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot) := by
    erw [Iso.trans_assoc, hAbsorbAssoc]
    rfl
  have hSymmTransAssoc : ∀ {X Y W' : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (α : X ≅ Y) (f : Y ≅ W'), α.symm ≪≫ α ≪≫ f = f := by
    intro X Y W' α f
    rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  have hSelfTransAssoc : ∀ {X Y W' : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (α : X ≅ Y) (f : X ≅ W'), α ≪≫ α.symm ≪≫ f = f := by
    intro X Y W' α f
    rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hAsIsoE : asIso eA.hom = eA := Iso.ext (asIso_hom eA.hom)
  have hEqIsoTransAssoc : ∀ {X Y Z Z' : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (p : X = Y) (q : Y = Z) (f : Z ≅ Z'),
      eqToIso p ≪≫ eqToIso q ≪≫ f = eqToIso (p.trans q) ≪≫ f := by
    intro X Y Z Z' p q f
    rw [← Iso.trans_assoc, eqToIso_trans]
  have hEqIsoReflX : ∀ {X : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : X = X),
      eqToIso p = Iso.refl X := fun p => rfl
  have hEqIsoSymmX : ∀ {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : X = Y),
      (eqToIso p).symm = eqToIso p.symm := fun p => Iso.ext rfl
  have hEqHomReflX : ∀ {X : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : X = X),
      eqToHom p = 𝟙 X := fun p => rfl
  have hEqIsoHomX : ∀ {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : X = Y),
      (eqToIso p).hom = eqToHom p := fun p => rfl
  have hEqIsoInvX : ∀ {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))} (p : X = Y),
      (eqToIso p).inv = eqToHom p.symm := fun p => rfl
  have hθinv1 : ((Cat.Hom.toNatIso (A.map.naturality
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc)).app
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))).symm =
    eqToIso (congrArg (fun q : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op T))).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) hW.symm) ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality ((πa ≫ ce xa) ≫ f).op.toLoc)).app
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))).symm ≪≫
    eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (congrArg (fun t : W ⟶ T =>
        ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW)) := by
    have h1 := congrArg Iso.symm (hATrans hW.symm
      (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))
    simp only [Iso.trans_symm, Iso.trans_assoc] at h1
    exact h1
  have hθinv2 : ((Cat.Hom.toNatIso (A.map.naturality
          (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc)).app
        (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))).symm =
    eqToIso (congrArg (fun q : W ⟶ T' =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op T'))).toFunctor.obj
            (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))) hW') ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce xa).op.toLoc)).app
        (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))).symm ≪≫
    eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (congrArg (fun t : W ⟶ T' =>
        ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) hW'.symm)) := by
    have h1 := congrArg Iso.symm (hATrans hW'
      (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))
    simp only [Iso.trans_symm, Iso.trans_assoc] at h1
    exact h1
  simp only [hx, hx']
  erw [atlasCompareIso_eq, atlasCompareIso_eq]
  simp [Iso.trans_assoc]
  congr 1
  congr 1
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, hEqIsoHomX]
  have hθinv1hom := congrArg Iso.hom hθinv1
  simp only [Iso.trans_hom, op_comp, Quiver.Hom.comp_toLoc] at hθinv1hom
  have hθinv2hom := congrArg Iso.hom hθinv2
  simp only [Iso.trans_hom, op_comp, Quiver.Hom.comp_toLoc] at hθinv2hom
  have hAfgSymmHom := congrArg Iso.hom hAfgSymm'
  simp only [Iso.trans_hom, op_comp, Quiver.Hom.comp_toLoc] at hAfgSymmHom
  have hMapIdConjHomApp : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ⟶ Y₂),
      ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁).inv ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ ≫
            ((Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₂).hom =
        φ := fun φ => hMapIdConjHom φ
  have hAbsorbAssocHom : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ Z₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ⟶ Y₂) (f : Y₂ ⟶ Z₂),
      ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁).inv ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ ≫
            ((Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₂).hom ≫ f =
        φ ≫ f := by
    intro V Y₁ Y₂ Z₂ φ f
    exact ((congrArg (fun z => ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁).inv ≫ z)
        (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ f) (hMapIdConjHomApp φ))
  have hcancel2 : ∀ {X X₂ Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op W))}
      (i : X ≅ Y) (p : X = X₂) (q : X₂ = X) (m : Y ⟶ Z),
      i.inv ≫ eqToHom p ≫ eqToHom q ≫ i.hom ≫ m = m := by
    intro X X₂ Y Z i p q m
    rw [eqToHom_trans_assoc, hEqHomReflX, Category.id_comp, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  erw [hAnatInvHom _ hb]
  erw [hAnatInvHom _ ha]
  simp only [Functor.mapIso_hom, op_comp, Quiver.Hom.comp_toLoc, Category.assoc]
  erw [Category.assoc ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))))).hom _ _]
  erw [hAbsorbAssocHom]
  erw [hθinv1hom]
  erw [hθinv2hom]
  erw [hAfgSymmHom]
  try erw [hAbsorbAssocHom]
  try erw [Functor.mapIso_inv]
  try erw [asIso_hom]
  repeat erw [hEqIsoHomX]
  repeat erw [Iso.trans_hom]
  repeat erw [Iso.symm_hom]
  repeat erw [hEqIsoInvX]
  simp only [hEqIsoHomX, hEqIsoInvX, Iso.symm_hom, Iso.trans_hom, eqToHom_trans_assoc,
    eqToHom_trans, Category.assoc, hEqHomReflX, Category.id_comp, Category.comp_id]
  erw [Category.assoc (eqToHom (show (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) = (𝒳.X.toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) hW.symm)) (((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor f.op.toLoc ((ce xa).op.toLoc ≫ πa.op.toLoc) (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc) rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).hom ≫ ((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.mapIso eA).inv ≫ ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW)))) (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hb.symm))]
  erw [Category.assoc ((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor f.op.toLoc ((ce xa).op.toLoc ≫ πa.op.toLoc) (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc) rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).hom (((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.mapIso eA).inv ≫ ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW))) ) (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hb.symm))]
  erw [hcancel2 ((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor f.op.toLoc ((ce xa).op.toLoc ≫ πa.op.toLoc) (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc) rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) (show (𝒳.X.toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) = (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) hW) (show (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) = (𝒳.X.toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from congrArg (fun q : W ⟶ T => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) hW.symm) ((((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.mapIso eA).inv ≫ ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW)))) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hb.symm)))]
  erw [Functor.mapIso_inv]
  erw [asIso_hom]
  erw [← Category.assoc ((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.map eA.hom) (((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.map eA.inv) ≫ ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW)))) (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hb.symm))]
  erw [← Category.assoc ((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.map eA.hom) ((𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.map eA.inv) (((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW))))]
  erw [← Functor.map_comp]
  erw [Iso.hom_inv_id]
  simp only [← Functor.map_comp_assoc, eqToHom_trans_assoc, eqToHom_trans, Category.assoc,
    hEqHomReflX, Category.id_comp, Category.comp_id, Iso.hom_inv_id, Functor.map_id]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  refine Eq.trans (b := ((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor (ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc πp.op.toLoc ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc) rfl)).app ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).inv ≫ (eqToHom (show (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) = (𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) from congrArg (fun q : W ⟶ T' => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))) hW')) ≫ ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T' => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) hW'.symm))) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) ha.symm)) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot))) ?_ ?_
  · exact (congrArg (fun z => ((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor (ce x').op.toLoc πp.op.toLoc ((ce x').op.toLoc ≫ πp.op.toLoc) rfl)).app x').inv ≫ (eqToHom (show (𝒳.X.toSchPseudofunctor.map ((ce x').op.toLoc ≫ πp.op.toLoc)).toFunctor.obj x' = (𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj x' from congrArg (fun q : W ⟶ T' => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW')) ≫ z) (Category.assoc ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv (eqToHom ((congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (show ((schemeStack A.U).toSchPseudofunctor.map (f.op.toLoc ≫ (ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) = ((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))).symm.trans (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) hW)))) (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hb.symm)))).trans (by
      erw [eqToHom_trans_assoc]
      erw [eqToHom_trans]
      try erw [eqToHom_trans]
      rfl)
  · exact congrArg (fun z => ((Cat.Hom.toNatIso (Pseudofunctor.mapComp' 𝒳.X.toSchPseudofunctor (ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc πp.op.toLoc ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc) rfl)).app ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).inv ≫ z) ((congrArg (fun z => (eqToHom (show (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) = (𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) from congrArg (fun q : W ⟶ T' => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))) hW')) ≫ z) (Category.assoc ((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T' => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) hW'.symm))) ((eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) ha.symm)) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot)))).symm).trans (Category.assoc (eqToHom (show (𝒳.X.toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) = (𝒳.X.toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) from congrArg (fun q : W ⟶ T' => (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))) hW')) (((Cat.Hom.toNatIso (A.map.naturality ((ce xa).op.toLoc ≫ πa.op.toLoc))).app (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).inv ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce xa).op.toLoc ≫ πa.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) (congrArg (fun t : W ⟶ T' => ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T')))) hW'.symm)))) ((eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) ha.symm)) ≫ (eqToHom (show ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T'))).toFunctor.obj (⟨⟨f ≫ s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T'))))).op.toLoc ≫ πp.op.toLoc)).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))))) = ((A.map.app (.mk (op W))).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj (((schemeStack A.U).toSchPseudofunctor.map ((ce ((A.map.app (.mk (op T))).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).op.toLoc ≫ πx.op.toLoc)).toFunctor.obj (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))))) from congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot)))).symm)


/-- The pointwise naturality of the atlas components of the descent modification:
for a morphism of schemes `f` and an atlas point `s`, the component `eqToHom ≫ αfam`
at the pulled-back point followed by the naturality isomorphism of `ψ` equals the
naturality isomorphism of the composite atlas transformation followed by the pullback
of the component at `s`. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.modification`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.modification_nat"]
theorem atlasDescentModification_nat {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b))
    (hθnat : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom ≫
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (θ e).hom) =
      (θ ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a ≪≫
        ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso e) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app b).symm)).hom ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app b).hom)
    (hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂)
    (pobj : ∀ ⦃T : Scheme.{u}⦄,
      𝒳.X.toSchPseudofunctor.obj (.mk (op T)) →
      𝒴.X.toSchPseudofunctor.obj (.mk (op T)))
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
    (cα : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (𝒴.X.toSchPseudofunctor.map (ce x).op.toLoc).toFunctor.obj (pobj x) ≅
        (ψ.app (.mk (op (cov x)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩))
    (hdata : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      Etale (ce x) ∧ Surjective (ce x) ∧ 𝒴.str (pobj x) = 𝒳.str x ∧
      ∀ {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov x) (h : f₁ ≫ ce x = f₂ ≫ ce x),
        atlasBetaHom A ψ (ce x) (cα x).hom f₁ ≫
            (θ (atlasLiftIso A (ce x) (cε x) f₁ f₂ h)).hom =
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) h) ≫
            atlasBetaHom A ψ (ce x) (cα x).hom f₂)
    (pmap : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))},
      (x₁ ⟶ x₂) → (pobj x₁ ⟶ pobj x₂))
    (hpmap : ∀ ⦃T : Scheme.{u}⦄ {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
      (φ : x₁ ⟶ x₂) {W : Scheme.{u}} (π₁ : W ⟶ cov x₁) (π₂ : W ⟶ cov x₂)
      (hW : π₁ ≫ ce x₁ = π₂ ≫ ce x₂),
      (𝒴.X.toSchPseudofunctor.map (π₁ ≫ ce x₁).op.toLoc).toFunctor.map (pmap φ) =
        atlasBetaHom A ψ (ce x₁) (cα x₁).hom π₁ ≫
          (θ (atlasCompareIso A (cε x₁) (cε x₂) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₁).op.toLoc π₁.op.toLoc (π₁ ≫ ce x₁).op.toLoc rfl)).app x₁).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x₁) hW) ≪≫
              (𝒳.X.toSchPseudofunctor.map (π₂ ≫ ce x₂).op.toLoc).toFunctor.mapIso
                (asIso φ) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x₂).op.toLoc π₂.op.toLoc (π₂ ≫ ce x₂).op.toLoc rfl)).app x₂)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x₂ ⟶ A.U)) from ⟨⟨cs x₂⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x₂).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x₂).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x₂).op.toLoc rfl).inv.toNatTrans.app (pobj x₂)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x₂)) hW.symm))
    (pLeft : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (hobj : ∀ ⦃T : Scheme.{u}⦄ (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      (pLeft.app (.mk (op T))).toFunctor.obj x = pobj x)
    (hpmapEq : ∀ ⦃T : Scheme.{u}⦄
      {x₁ x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))} (φ : x₁ ⟶ x₂),
      eqToHom (hobj x₁) ≫ pmap φ =
        (pLeft.app (.mk (op T))).toFunctor.map φ ≫ eqToHom (hobj x₂))
    (hpLeftNat : ∀ ⦃T' T : Scheme.{u}⦄ (a : T' ⟶ T)
      (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T)))
      {W : Scheme.{u}}
      (π₁ : W ⟶ cov ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
      (π₂ : W ⟶ cov x)
      (hW : (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫ a =
        π₂ ≫ ce x),
      eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj z)
          (hobj ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))).symm ≫
        (𝒴.X.toSchPseudofunctor.map
          (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.map
          ((pLeft.naturality a.op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z)) (hobj x)) =
        atlasBetaHom A ψ
            (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x))
            (cα ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).hom π₁ ≫
          (θ (atlasCompareIso A
            (cε ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) (cε x) π₁ π₂
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                π₁.op.toLoc
                (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                rfl)).app
                  ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                a.op.toLoc
                (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
                ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
                  a).op.toLoc rfl)).app x).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) hW) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce x).op.toLoc π₂.op.toLoc (π₂ ≫ ce x).op.toLoc rfl)).app x)))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality π₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs x⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map π₂.op.toLoc).toFunctor.map (cα x).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce x).op.toLoc π₂.op.toLoc
              (π₂ ≫ ce x).op.toLoc rfl).inv.toNatTrans.app (pobj x)) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj x)) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp'
            a.op.toLoc
            (π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)).op.toLoc
            ((π₁ ≫ ce ((𝒳.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x)) ≫
              a).op.toLoc rfl).hom.toNatTrans.app (pobj x))
    (αfam : ∀ ⦃T : Scheme.{u}⦄ (s : T ⟶ A.U),
      pobj ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶
        (ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
    (hαfam : ∀ ⦃T W : Scheme.{u}⦄ (s : T ⟶ A.U)
      (f : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))),
      (𝒴.X.toSchPseudofunctor.map
          (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.map
          (αfam s) =
        atlasBetaHom A ψ
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
            (cα ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom f ≫
          (θ (atlasCompareIso A
            (cε ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
            ((Cat.Hom.toNatIso (A.map.naturality
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
            f (𝟙 W)
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                f.op.toLoc
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
                rfl)).app
                  ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                  ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))).hom ≫
          eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
            (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                (((schemeStack A.U).toSchPseudofunctor.map
                  (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
              (((schemeStack A.U).toSchPseudofunctor.map
                (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
              HodgeAtoms.Stack.pt_injective (Category.id_comp
                ((f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≫
          ((Cat.Hom.toNatIso (ψ.naturality
              (f ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) :
    ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (s : T ⟶ A.U),
      (eqToHom (hobj _) ≫ αfam (f ≫ s)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom =
      ((Cat.Hom.toNatIso ((A.map.vcomp pLeft).naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (eqToHom (hobj _) ≫ αfam s) := by
  intro T' T f s
  classical
  set x := (A.map.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) with hx
  set xa := (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x with hxa
  set x' := (A.map.app (.mk (op T'))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩) with hx'
  set eA : x' ≅ xa :=
    (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) with heA
  -- transport helpers
  have eqToHom_self : ∀ {W : Scheme.{u}}
      {Y : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro W Y h
    cases h
    rfl
  have htransY : ∀ {U T'' : Scheme.{u}} {s₁ s₂ : U ⟶ T''} (h : s₁ = s₂)
      {Z₁ Z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T''))} (m : Z₁ ⟶ Z₂),
      (𝒴.X.toSchPseudofunctor.map s₁.op.toLoc).toFunctor.map m =
        eqToHom (congrArg (fun q : U ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₁) h) ≫
        (𝒴.X.toSchPseudofunctor.map s₂.op.toLoc).toFunctor.map m ≫
        eqToHom (congrArg (fun q : U ⟶ T'' =>
          (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj Z₂) h.symm) := by
    intro U T'' s₁ s₂ h Z₁ Z₂ m
    cases h
    simp only [eqToHom_self, Category.id_comp, Category.comp_id]
  have hmcinvY : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (g : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e g z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hmchomYa : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (g : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
      (m : (𝒴.X.toSchPseudofunctor.map (g ≫ e).op.toLoc).toFunctor.obj z ⟶ Z),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫ m = m := by
    intro T₁ V U e g z Z m
    rw [← Category.assoc, ← Cat.Hom₂.comp_app, Iso.hom_inv_id]
    simp only [Cat.Hom₂.id_app, Category.id_comp]
  have hmcinvYa : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (g : U ⟶ V)
      (z : 𝒴.X.toSchPseudofunctor.obj (.mk (op T₁)))
      {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op U))}
      (m : (𝒴.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((𝒴.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj z) ⟶ Z),
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z ≫ m = m := by
    intro T₁ V U e g z Z m
    rw [← Category.assoc, hmcinvY, Category.id_comp]
  -- pulling a morphism back along `f` and then along `t` is the pullback along `t ≫ f`
  have hmapcompY : ∀ {U : Scheme.{u}} (t : U ⟶ T')
      {Z₁ Z₂ : 𝒴.X.toSchPseudofunctor.obj (.mk (op T))} (m : Z₁ ⟶ Z₂),
      (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map m) =
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).inv.toNatTrans.app Z₁ ≫
          (𝒴.X.toSchPseudofunctor.map (t ≫ f).op.toLoc).toFunctor.map m ≫
          (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).hom.toNatTrans.app Z₂ := by
    intro U t Z₁ Z₂ m
    have hnat : (𝒴.X.toSchPseudofunctor.map (t ≫ f).op.toLoc).toFunctor.map m ≫
          (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).hom.toNatTrans.app Z₂ =
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).hom.toNatTrans.app Z₁ ≫
          (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map m) :=
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
        rfl).hom.toNatTrans.naturality m
    calc (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map m)
        = (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
              rfl).inv.toNatTrans.app Z₁ ≫
            ((𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
                rfl).hom.toNatTrans.app Z₁ ≫
              (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
                ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map m)) := by
          rw [← Category.assoc, hmcinvY, Category.id_comp]
      _ = (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
              rfl).inv.toNatTrans.app Z₁ ≫
            ((𝒴.X.toSchPseudofunctor.map (t ≫ f).op.toLoc).toFunctor.map m ≫
              (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
                rfl).hom.toNatTrans.app Z₂) := by
          rw [← hnat]
      _ = (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).inv.toNatTrans.app Z₁ ≫
          (𝒴.X.toSchPseudofunctor.map (t ≫ f).op.toLoc).toFunctor.map m ≫
          (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc
            rfl).hom.toNatTrans.app Z₂ := rfl
  have hθeq : ∀ {U : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op U))} (p : a = b),
      (θ (eqToIso (congrArg ((A.map.app (.mk (op U))).toFunctor.obj) p))).hom =
        eqToHom (congrArg ((ψ.app (.mk (op U))).toFunctor.obj) p) := by
    intro U a b p
    subst p
    have h := hθcoc (Iso.refl ((A.map.app (.mk (op U))).toFunctor.obj a))
      (Iso.refl ((A.map.app (.mk (op U))).toFunctor.obj a))
    simp only [Iso.refl_trans] at h
    have hh := congrArg Iso.hom h
    simp only [Iso.trans_hom] at hh
    have hid : (θ (Iso.refl ((A.map.app (.mk (op U))).toFunctor.obj a))).hom = 𝟙 _ :=
      (cancel_epi (θ (Iso.refl ((A.map.app (.mk (op U))).toFunctor.obj a))).hom).mp
        (by simpa using hh.symm)
    simpa using hid
  -- the common refinement `W` of the three covers
  let W1 : Scheme.{u} := Limits.pullback (ce x') (ce xa)
  let πp1 : W1 ⟶ cov x' := Limits.pullback.fst _ _
  let πa1 : W1 ⟶ cov xa := Limits.pullback.snd _ _
  have hW1 : πp1 ≫ ce x' = πa1 ≫ ce xa := Limits.pullback.condition
  let W : Scheme.{u} := Limits.pullback (πa1 ≫ ce xa ≫ f) (ce x)
  let πW : W ⟶ W1 := Limits.pullback.fst _ _
  let πp : W ⟶ cov x' := πW ≫ πp1
  let πa : W ⟶ cov xa := πW ≫ πa1
  let πx : W ⟶ cov x := Limits.pullback.snd _ _
  have hπp : πp = πW ≫ πp1 := rfl
  have hπa : πa = πW ≫ πa1 := rfl
  have hW' : πp ≫ ce x' = πa ≫ ce xa := by
    simp only [hπp, hπa, Category.assoc, hW1]
  have hW : (πa ≫ ce xa) ≫ f = πx ≫ ce x := by
    simp only [hπa, Category.assoc]
    exact Limits.pullback.condition
  haveI : Etale (ce x) := (hdata x).1
  haveI : Surjective (ce x) := (hdata x).2.1
  haveI : Etale (ce xa) := (hdata xa).1
  haveI : Surjective (ce xa) := (hdata xa).2.1
  haveI : Etale (ce x') := (hdata x').1
  haveI : Surjective (ce x') := (hdata x').2.1
  haveI : Etale (πa ≫ ce xa) := inferInstance
  haveI : Surjective (πa ≫ ce xa) := inferInstance
  have hθgen : ∀ {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W))}
      (e₁ : (A.map.app (.mk (op W))).toFunctor.obj a ≅
        (A.map.app (.mk (op W))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op W))).toFunctor.obj b ≅
        (A.map.app (.mk (op W))).toFunctor.obj c)
      {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (ψ.app (.mk (op W))).toFunctor.obj c ⟶ Z),
      (θ e₁).hom ≫ (θ e₂).hom ≫ g = (θ (e₁ ≪≫ e₂)).hom ≫ g := by
    intro a b c e₁ e₂ Z g
    rw [← Category.assoc, ← Iso.trans_hom, ← hθcoc]
  -- the tail of `hpmap` followed by `β` at `xa` cancels
  have hMxa : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (ψ.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map πa.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov xa ⟶ A.U)) from ⟨⟨cs xa⟩⟩)) ⟶ Z),
      ((Cat.Hom.toNatIso (ψ.naturality πa.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov xa ⟶ A.U)) from ⟨⟨cs xa⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map πa.op.toLoc).toFunctor.map (cα xa).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce xa).op.toLoc πa.op.toLoc
          (πa ≫ ce xa).op.toLoc rfl).inv.toNatTrans.app (pobj xa) ≫
        atlasBetaHom A ψ (ce xa) (cα xa).hom πa ≫ g = g := by
    intro Z g
    rw [atlasBetaHom_eq]
    simp only [Category.assoc, hmcinvYa, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  -- the tail of `hpLeftNat` followed by `β` at `x` cancels
  have hMx : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
      (g : (ψ.app (.mk (op W))).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map πx.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))⟩⟩)) ⟶ Z),
      ((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv ≫
        (𝒴.X.toSchPseudofunctor.mapComp' (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl).inv.toNatTrans.app (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫
        atlasBetaHom A ψ (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) (cα ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom πx ≫ g = g := by
    intro Z g
    rw [atlasBetaHom_eq]
    simp only [Category.assoc, hmcinvYa, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  -- the naturality component of the composite transformation
  have hvcomp : ((Cat.Hom.toNatIso ((A.map.vcomp pLeft).naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom =
      (pLeft.app (.mk (op T'))).toFunctor.map eA.hom ≫
        ((Cat.Hom.toNatIso (pLeft.naturality f.op.toLoc)).app x).hom := by
    have h := CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app A.map pLeft
      f.op.toLoc (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
    rw [heA]
    exact h
  -- `pLeft` applied to `eA.hom`, through `pmap`
  have hpLeftMapEq : (pLeft.app (.mk (op T'))).toFunctor.map eA.hom =
      eqToHom (hobj x') ≫ pmap eA.hom ≫ eqToHom (hobj xa).symm := by
    have h := hpmapEq eA.hom
    calc (pLeft.app (.mk (op T'))).toFunctor.map eA.hom
        = ((pLeft.app (.mk (op T'))).toFunctor.map eA.hom ≫ eqToHom (hobj xa)) ≫
            eqToHom (hobj xa).symm := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_self, Category.comp_id]
      _ = eqToHom (hobj x') ≫ pmap eA.hom ≫ eqToHom (hobj xa).symm := by
          rw [← h, Category.assoc]
  -- the pullback of the `pLeft` naturality component, from `hpLeftNat`
  have hpLeftNat' : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (pLeft.naturality f.op.toLoc)).app x).hom) =
      eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj z)
          (hobj xa)) ≫
        (atlasBetaHom A ψ (ce xa) (cα xa).hom πa ≫
          (θ (atlasCompareIso A (cε xa) (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) πa πx
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
                rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
              eqToIso (congrArg (fun q : W ⟶ T =>
                (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
              ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))))).hom ≫
          (((Cat.Hom.toNatIso (ψ.naturality πx.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (cov x ⟶ A.U)) from ⟨⟨cs ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))⟩⟩)).hom ≫
            (𝒴.X.toSchPseudofunctor.map πx.op.toLoc).toFunctor.map (cα ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).inv ≫
            (𝒴.X.toSchPseudofunctor.mapComp' (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl).inv.toNatTrans.app (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫
          eqToHom (congrArg (fun q : W ⟶ T =>
            (𝒴.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) hW.symm) ≫
          (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
            ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≫
        eqToHom ((congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) (hobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) := by
    have hnat := hpLeftNat f ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πa πx hW
    have h2 := congrArg (fun z =>
      eqToHom (congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj z)
          (hobj xa)) ≫ z ≫
        eqToHom ((congrArg (fun z =>
          (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) (hobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) hnat
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_self,
      Category.comp_id, Category.id_comp] at h2 ⊢
    exact h2
  -- the pullback along `πa ≫ ce xa` of the `f`-pullback of the component at `s`
  have hαfix : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (eqToHom (hobj ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ αfam s)) =
      eqToHom (congrArg ((𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj)
          (congrArg ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj) (hobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
            ((πa ≫ ce xa) ≫ f).op.toLoc rfl).inv.toNatTrans.app (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj (pobj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) hW) ≫
        (𝒴.X.toSchPseudofunctor.map (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.map (αfam s) ≫
        eqToHom (congrArg (fun r : W ⟶ T =>
          (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW.symm) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
            ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
          ((ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    rw [Functor.map_comp, Functor.map_comp, hmapcompY (πa ≫ ce xa) (αfam s),
      htransY hW (αfam s)]
    simp only [hx, Category.assoc, eqToHom_map]
    rfl
  -- distribution equations for the pullback along `πa ≫ ce xa`
  have hd1 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        ((eqToHom (hobj x') ≫ αfam (f ≫ s)) ≫
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (eqToHom (hobj x') ≫ αfam (f ≫ s)) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  have hd2 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        (eqToHom (hobj x') ≫ αfam (f ≫ s)) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (eqToHom (hobj x')) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (αfam (f ≫ s)) :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  have hd3 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso ((A.map.vcomp pLeft).naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
          (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (eqToHom (hobj ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ αfam s)) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso ((A.map.vcomp pLeft).naturality f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          ((𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (eqToHom (hobj ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ αfam s)) :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  have hd4 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        ((pLeft.app (.mk (op T'))).toFunctor.map eA.hom ≫
          ((Cat.Hom.toNatIso (pLeft.naturality f.op.toLoc)).app x).hom) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          ((pLeft.app (.mk (op T'))).toFunctor.map eA.hom) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (pLeft.naturality f.op.toLoc)).app x).hom) :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  have hd5 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        (eqToHom (hobj x') ≫ pmap eA.hom ≫ eqToHom (hobj xa).symm) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (eqToHom (hobj x')) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (pmap eA.hom ≫ eqToHom (hobj xa).symm) :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  have hd6 : (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        (pmap eA.hom ≫ eqToHom (hobj xa).symm) =
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (pmap eA.hom) ≫
        (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
          (eqToHom (hobj xa).symm) :=
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map_comp _ _
  -- now the computation after pullback along `πa ≫ ce xa`
  refine eq_of_pullback_map_eq_of_etale_surjective (πa ≫ ce xa) inferInstance inferInstance ?_
  rw [hd1, hd2]
  show _ = (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso ((A.map.vcomp pLeft).naturality f.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (eqToHom (hobj ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ αfam s))
  rw [hd3, hvcomp]
  show _ = (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        ((pLeft.app (.mk (op T'))).toFunctor.map eA.hom ≫
          ((Cat.Hom.toNatIso (pLeft.naturality f.op.toLoc)).app x).hom) ≫ _
  rw [hd4, hpLeftMapEq, hd5, hd6, eqToHom_map, eqToHom_map,
    htransY hW'.symm (pmap eA.hom), hpmap eA.hom πp πa hW', hpLeftNat']
  refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) hαfix.symm)
  simp only [hx, hxa, hx']
  rw [htransY hW'.symm (αfam (f ≫ s)), hαfam (f ≫ s) πp, hαfam s πx]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_self,
    Category.id_comp, Category.comp_id]
  simp only [hmchomYa, hmcinvYa, hMxa, hMx, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_self, Category.id_comp, Category.comp_id]
  congr 1
  rw [hθgen, hθgen]
  -- the remaining θ/ψ tail identity
  have hIsoSymmTrans : ∀ {V : Scheme.{u}}
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (i : X ≅ Y) (j : Y ≅ Z),
      i.symm ≪≫ i ≪≫ j = j := by
    intro V X Y Z i j
    simp [← Iso.trans_assoc]
  have hIsoTransSymm : ∀ {V : Scheme.{u}}
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (i : X ≅ Y) (j : X ≅ Z),
      i ≪≫ i.symm ≪≫ j = j := by
    intro V X Y Z i j
    simp [← Iso.trans_assoc]
  have hcmpComp : ∀ {T₁ T₂ T₃ V₁ V₂ V₃ W : Scheme.{u}} {e₁ : V₁ ⟶ T₁} {e₂ : V₂ ⟶ T₂}
      {e₃ : V₃ ⟶ T₃}
      {x₁ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))}
      {x₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₂))}
      {x₃ : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₃))}
      {s₁ : V₁ ⟶ A.U} {s₂ : V₂ ⟶ A.U} {s₃ : V₃ ⟶ A.U}
      (ε₁ : (A.map.app (.mk (op V₁))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₁ ⟶ A.U)) from ⟨⟨s₁⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map e₁.op.toLoc).toFunctor.obj x₁)
      (ε₂ : (A.map.app (.mk (op V₂))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₂ ⟶ A.U)) from ⟨⟨s₂⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map e₂.op.toLoc).toFunctor.obj x₂)
      (ε₃ : (A.map.app (.mk (op V₃))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V₃ ⟶ A.U)) from ⟨⟨s₃⟩⟩) ≅
        (𝒳.X.toSchPseudofunctor.map e₃.op.toLoc).toFunctor.obj x₃)
      (f₁ : W ⟶ V₁) (f₂ : W ⟶ V₂) (f₃ : W ⟶ V₃)
      (κ₁₂ : (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e₁.op.toLoc).toFunctor.obj x₁) ≅
        (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e₂.op.toLoc).toFunctor.obj x₂))
      (κ₂₃ : (𝒳.X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e₂.op.toLoc).toFunctor.obj x₂) ≅
        (𝒳.X.toSchPseudofunctor.map f₃.op.toLoc).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map e₃.op.toLoc).toFunctor.obj x₃)),
      atlasCompareIso A ε₁ ε₂ f₁ f₂ κ₁₂ ≪≫ atlasCompareIso A ε₂ ε₃ f₂ f₃ κ₂₃ =
        atlasCompareIso A ε₁ ε₃ f₁ f₃ (κ₁₂ ≪≫ κ₂₃) := by
    intro T₁ T₂ T₃ V₁ V₂ V₃ W e₁ e₂ e₃ x₁ x₂ x₃ s₁ s₂ s₃ ε₁ ε₂ ε₃ f₁ f₂ f₃ κ₁₂ κ₂₃
    rw [atlasCompareIso_eq, atlasCompareIso_eq, atlasCompareIso_eq]
    simp only [Iso.trans_assoc, hIsoSymmTrans, Functor.mapIso_symm]
  have hκtot : (((atlasCompareIso A (cε x') (cε xa) πp πa
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
              (asIso eA.hom) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa)) ≪≫
        atlasCompareIso A (cε xa)
          (cε ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) πa πx
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ) ≪≫
      atlasCompareIso A
        (cε ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
        ((Cat.Hom.toNatIso (A.map.naturality
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
        πx (𝟙 W)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))) =
    atlasCompareIso A (cε x')
      ((Cat.Hom.toNatIso (A.map.naturality
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
      πp (𝟙 W)
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) := by
    have h1 := hcmpComp (cε x') (cε xa)
      (cε ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) πp πa πx
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa))
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))
    have h2 := hcmpComp (cε x')
      (cε ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
      ((Cat.Hom.toNatIso (A.map.naturality
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
      πp πx (𝟙 W)
      ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa)) ≪≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))))
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)
    calc ((atlasCompareIso A (cε x') (cε xa) πp πa (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
              (asIso eA.hom) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa))) ≪≫ atlasCompareIso A (cε xa) (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) πa πx (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) ≪≫ atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πx (𝟙 W) (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) =
        (atlasCompareIso A (cε x') (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) πp πx ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
              (asIso eA.hom) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa)) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))))) ≪≫ atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πx (𝟙 W) (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) :=
      congrArg (· ≪≫ atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πx (𝟙 W) (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) h1
      _ = atlasCompareIso A (cε x') ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πp (𝟙 W) (((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
              (asIso eA.hom) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa)) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) :=
        h2
      _ = atlasCompareIso A (cε x') ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πp (𝟙 W) (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) := by
        congr 1
        change ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T' =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
            (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
              (asIso eA.hom) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa)) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce xa).op.toLoc πa.op.toLoc (πa ≫ ce xa).op.toLoc rfl)).app xa).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
            eqToIso (congrArg (fun q : W ⟶ T =>
              (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))))) ≪≫ (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
            (ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc πx.op.toLoc
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc
            rfl)).app
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
              ((𝒳.X.toSchPseudofunctor.map
                (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) = (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)
        simp only [Iso.trans_assoc, hIsoTransSymm]
  have hATrans : ∀ {W Tt : Scheme.{u}} {r₁ r₂ : W ⟶ Tt} (h : r₁ = r₂)
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op Tt))),
      ((Cat.Hom.toNatIso (A.map.naturality r₁.op.toLoc)).app pt) =
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
          (congrArg (fun t : W ⟶ Tt =>
            ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj pt) h)) ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality r₂.op.toLoc)).app pt) ≪≫
        eqToIso (congrArg (fun t : W ⟶ Tt =>
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op Tt))).toFunctor.obj pt)) h.symm) := by
    intro W Tt r₁ r₂ h pt
    cases h
    simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  have hψTrans : ∀ {W Tt : Scheme.{u}} {r₁ r₂ : W ⟶ Tt} (h : r₁ = r₂)
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op Tt))),
      ((Cat.Hom.toNatIso (ψ.naturality r₁.op.toLoc)).app pt).hom ≫
          eqToHom (congrArg (fun t : W ⟶ Tt =>
            (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
              ((ψ.app (.mk (op Tt))).toFunctor.obj pt)) h) =
        eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
          (congrArg (fun t : W ⟶ Tt =>
            ((schemeStack A.U).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj pt) h)) ≫
        ((Cat.Hom.toNatIso (ψ.naturality r₂.op.toLoc)).app pt).hom := by
    intro W Tt r₁ r₂ h pt
    cases h
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hψcomp : ((Cat.Hom.toNatIso (ψ.naturality ((πa ≫ ce xa) ≫ f).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
        ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
          ((ψ.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
    eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))) ≫
    ((Cat.Hom.toNatIso (ψ.naturality (πa ≫ ce xa).op.toLoc)).app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).hom ≫
    (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) := by
    have hmain := Pseudofunctor.StrongTrans.naturality_comp'_hom_app ψ f.op.toLoc
      (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
    have hsub : ∀ {W : Scheme.{u}}
        {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W))}
        (m n : a ⟶ b), m = n :=
      fun {W a b} m n => Discrete.hom_eq (X := a.down) (Y := b.down)
    have hEq : ((schemeStack A.U).toSchPseudofunctor.mapComp' f.op.toLoc
          (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
      eqToHom (HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s)) :=
      hsub _ _
    have key : (ψ.naturality ((πa ≫ ce xa) ≫ f).op.toLoc).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) ≫
        (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
          ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
            ((ψ.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
      eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map
              ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))) ≫
      (ψ.naturality (πa ≫ ce xa).op.toLoc).hom.toNatTrans.app
        (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ≫
      (𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
        ((ψ.naturality f.op.toLoc).hom.toNatTrans.app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
      rw [hmain, hEq]
      erw [eqToHom_map]
      simp only [Category.assoc, hmcinvY, Category.comp_id]
      erw [Category.comp_id]
    exact key
  have hsub : ∀ {W : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op W))}
      (m n : a ⟶ b), m = n :=
    fun {W a b} m n => Discrete.hom_eq (X := a.down) (Y := b.down)
  have hmcInvX : ∀ {T₁ V U : Scheme.{u}} (e : V ⟶ T₁) (g : U ⟶ V)
      (z : 𝒳.X.toSchPseudofunctor.obj (.mk (op T₁))),
      (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).inv.toNatTrans.app z ≫
        (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc g.op.toLoc (g ≫ e).op.toLoc
          rfl).hom.toNatTrans.app z = 𝟙 _ := by
    intro T₁ V U e g z
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
    rfl
  have hAnatCompHom : (A.map.naturality ((πa ≫ ce xa) ≫ f).op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) ≫
      (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
        ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
    eqToHom (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))) ≫
    (A.map.naturality (πa ≫ ce xa).op.toLoc).hom.toNatTrans.app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ≫
    (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
      ((A.map.naturality f.op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    have hmain := Pseudofunctor.StrongTrans.naturality_comp'_hom_app A.map f.op.toLoc
      (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
    have hEq : ((schemeStack A.U).toSchPseudofunctor.mapComp' f.op.toLoc
          (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
      eqToHom (HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s)) :=
      hsub _ _
    rw [hmain, hEq]
    erw [eqToHom_map]
    simp only [Category.assoc, hmcInvX, Category.comp_id]
    erw [Category.comp_id]
  have hAnatIdHom : ∀ {V : Scheme.{u}}
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V)))
      (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj pt =
        pt),
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).inv ≫
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj pt)).hom := by
    intro V pt hpt
    have hIdHom : (A.map.naturality (𝟙 V).op.toLoc).hom.toNatTrans.app pt ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
            ((A.map.app (.mk (op V))).toFunctor.obj pt) =
        eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) := by
      have h := Pseudofunctor.StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app A.map
        (𝟙 (.mk (op V))) rfl pt
      rw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId] at h
      have hEqF : ((schemeStack A.U).toSchPseudofunctor.mapId
            (.mk (op V))).hom.toNatTrans.app pt = eqToHom hpt := hsub _ _
      rw [hEqF] at h
      erw [eqToHom_map] at h
      exact h
    have hcancel : (A.map.naturality (𝟙 V).op.toLoc).inv.toNatTrans.app pt ≫
          (A.map.naturality (𝟙 V).op.toLoc).hom.toNatTrans.app pt = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    show (A.map.naturality (𝟙 V).op.toLoc).inv.toNatTrans.app pt ≫
        eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) =
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app
        ((A.map.app (.mk (op V))).toFunctor.obj pt)
    rw [← hIdHom]
    erw [← Category.assoc, hcancel, Category.id_comp]
  have hAnatInvHom : ∀ {V : Scheme.{u}}
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V)))
      (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj pt =
        pt),
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).inv =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj pt)).hom ≫
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt.symm) := by
    intro V pt hpt
    have hHom : ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).hom ≫
          ((Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
              ((A.map.app (.mk (op V))).toFunctor.obj pt)).hom =
        eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) := by
      have h2 := congrArg (fun z => ((Cat.Hom.toNatIso
        (A.map.naturality (𝟙 V).op.toLoc)).app pt).hom ≫ z) (hAnatIdHom pt hpt)
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
      exact h2.symm
    have h3 : eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) ≫
          eqToHom (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt.symm) = 𝟙 _ := by
      rw [eqToHom_trans]
      exact eqToHom_refl ((A.map.app (.mk (op V))).toFunctor.obj pt) _
    have h4 := congrArg (fun z => ((Cat.Hom.toNatIso
      (A.map.naturality (𝟙 V).op.toLoc)).app pt).inv ≫ z) h3
    rw [← Category.assoc, hAnatIdHom pt hpt] at h4
    simpa using h4.symm
  have hMapIdConjHom : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ⟶ Y₂),
      (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app Y₁ ≫
          (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.map φ ≫
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₂ =
        φ := by
    intro V Y₁ Y₂ φ
    have hnat := (𝒳.X.toSchPseudofunctor.mapId
      (.mk (op V))).hom.toNatTrans.naturality φ
    have hcancel : (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).inv.toNatTrans.app Y₁ ≫
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V))).hom.toNatTrans.app Y₁ = 𝟙 _ := by
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    erw [hnat, ← Category.assoc, hcancel, Category.id_comp]
    rfl
  have hJiso : ∀ {V : Scheme.{u}}
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V)))
      (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj pt =
        pt),
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).symm ≪≫
          eqToIso (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt) =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj pt)) := by
    intro V pt hpt
    apply Iso.ext
    exact hAnatIdHom pt hpt
  have hJinv : ∀ {V : Scheme.{u}}
      (pt : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V)))
      (hpt : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.obj pt =
        pt),
      ((Cat.Hom.toNatIso (A.map.naturality (𝟙 V).op.toLoc)).app pt).symm =
        ((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app
            ((A.map.app (.mk (op V))).toFunctor.obj pt)) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt.symm) := by
    intro V pt hpt
    rw [← hJiso pt hpt]
    erw [Iso.trans_assoc, eqToIso_trans]
    rw [show eqToIso ((congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt).trans
        (congrArg ((A.map.app (.mk (op V))).toFunctor.obj) hpt.symm)) =
      Iso.refl _ from rfl]
    exact (Iso.trans_refl _).symm
  have hMapIdConjIso : ∀ {V : Scheme.{u}}
      {Y₁ Y₂ : 𝒳.X.toSchPseudofunctor.obj (.mk (op V))} (φ : Y₁ ≅ Y₂),
      (((Cat.Hom.toNatIso
          (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₁).symm ≪≫
        (𝒳.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso φ ≪≫
          ((Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))).app Y₂)) = φ := by
    intro V Y₁ Y₂ φ
    apply Iso.ext
    exact hMapIdConjHom φ.hom
  have hAcompIso : ((Cat.Hom.toNatIso (A.map.naturality
          ((πa ≫ ce xa) ≫ f).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
        (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) =
    eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))) ≪≫
    ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce xa).op.toLoc)).app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≪≫
    (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso eA := by
    apply Iso.ext
    exact hAnatCompHom
  have hAfgSymm : ((Cat.Hom.toNatIso (A.map.naturality
          ((πa ≫ ce xa) ≫ f).op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).symm =
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
        (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≪≫
    ((𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso eA).symm ≪≫
    ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce xa).op.toLoc)).app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
    (eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s)))).symm := by
    have hAfg : ((Cat.Hom.toNatIso (A.map.naturality
            ((πa ≫ ce xa) ≫ f).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
      eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map
              ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
            ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
              (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s))) ≪≫
      ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce xa).op.toLoc)).app
        (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≪≫
      (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso eA ≪≫
      (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
          (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm) := by
      have h1 : ((Cat.Hom.toNatIso (A.map.naturality
              ((πa ≫ ce xa) ≫ f).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((Cat.Hom.toNatIso (A.map.naturality
              ((πa ≫ ce xa) ≫ f).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
              (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))) ≪≫
            (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
              (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
                ((A.map.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm) := by
        simp [Iso.trans_assoc]
      rw [h1, hAcompIso]
      simp only [Iso.trans_assoc]
    rw [hAfg]
    simp only [Iso.trans_symm, Iso.trans_assoc] <;> rfl
  have hAfgSymm' : ((Cat.Hom.toNatIso (A.map.naturality
          ((πa ≫ ce xa) ≫ f).op.toLoc)).app
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))).symm =
    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' f.op.toLoc
        (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl)).app
          ((A.map.app (.mk (op T))).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))) ≪≫
    ((𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso eA).symm ≪≫
    ((Cat.Hom.toNatIso (A.map.naturality (πa ≫ ce xa).op.toLoc)).app
      (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))))).symm ≪≫
    (eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
      (show ((schemeStack A.U).toSchPseudofunctor.map ((πa ≫ ce xa) ≫ f).op.toLoc).toFunctor.obj
            (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))) =
          ((schemeStack A.U).toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              (⟨⟨s⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)))) from
        HodgeAtoms.Stack.pt_injective (Category.assoc (πa ≫ ce xa) f s)))).symm  := by
      exact hAfgSymm
  have hptTot : ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) =
      ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
        (((schemeStack A.U).toSchPseudofunctor.map
          (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) :=
    HodgeAtoms.Stack.pt_injective (by
      have e1 : (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s =
          ((πa ≫ ce xa) ≫ f) ≫ s :=
        congrArg (· ≫ s) hW.symm
      have e2 : ((πa ≫ ce xa) ≫ f) ≫ s =
          (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) ≫ (f ≫ s) := by
        rw [Category.assoc (πa ≫ ce xa) f s]
        exact congrArg (· ≫ (f ≫ s)) hW'.symm
      show (𝟙 W) ≫ ((πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) ≫ (f ≫ s)) =
          (𝟙 W) ≫ ((πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)
      rw [Category.id_comp, Category.id_comp, ← e2, ← e1])
  have hcmpAnat : atlasCompareIso A (cε x')
        ((Cat.Hom.toNatIso (A.map.naturality
            (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
        πp (𝟙 W)
        (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm) =
      atlasCompareIso A
          (cε ((A.map.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))
          ((Cat.Hom.toNatIso (A.map.naturality
              (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))
          πp (𝟙 W)
          (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
              (ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc
              πp.op.toLoc
              (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc
              rfl)).app
                ((A.map.app (.mk (op T'))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).symm ≪≫
            ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                ((𝒳.X.toSchPseudofunctor.map
                  (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj
                  ((A.map.app (.mk (op T'))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))).symm) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot) := atlasDescentModification_nat_cmp_aux A cov ce cs cε f s eA πa πp πx hW hW' hptTot hAnatInvHom hMapIdConjHom hAfgSymm' hATrans
  have hθeqTot : (θ (eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot))).hom =
      eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hptTot) :=
    hθeq hptTot
  have hθtrans : (θ (atlasCompareIso A (cε ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) πp (𝟙 W) ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc πp.op.toLoc (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).symm ≪≫ ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app ((𝒳.X.toSchPseudofunctor.map (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))).symm)) ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj) hptTot))).hom =
      (θ (atlasCompareIso A (cε ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) ((Cat.Hom.toNatIso (A.map.naturality (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)) πp (𝟙 W) ((((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' (ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc πp.op.toLoc (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).symm ≪≫ ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app ((𝒳.X.toSchPseudofunctor.map (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc).toFunctor.obj ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)))).symm)))).hom ≫ eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj) hptTot) := by
    simp only [hθcoc, Iso.trans_hom, hθeqTot]
    try congr 1
    try exact hθeqTot
  simp only [hκtot, hcmpAnat, hθcoc, Iso.trans_hom, hθeq, eqToHom_trans,
    eqToHom_trans_assoc, Category.assoc]
  erw [hθtrans]
  erw [← Category.assoc
    (((Cat.Hom.toNatIso (ψ.naturality (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)).hom)
    (eqToHom (congrArg (fun t : W ⟶ T' =>
      (𝒴.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
        ((ψ.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) hW'))
    ((𝒴.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.map
      (((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom))]
  rw [@hψTrans _ _ (πp ≫ ce ((A.map.app (.mk (op T'))).toFunctor.obj (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩))) (πa ≫ ce xa) hW' (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f ≫ s⟩⟩)]
  erw [← Category.assoc
    (((Cat.Hom.toNatIso (ψ.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom)
    (eqToHom (congrArg (fun r : W ⟶ T =>
      (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
        ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW.symm))
    ((𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
      ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
        ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))]
  rw [@hψTrans _ _ (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((πa ≫ ce xa) ≫ f) hW.symm (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)]
  simp only [Category.assoc]
  rw [hψcomp]
  simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc]
  refine Eq.trans (b := atlasBetaHom A ψ (ce x') (cα x').hom πp ≫ (θ (atlasCompareIso A (cε x') ((Cat.Hom.toNatIso (A.map.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) πp (𝟙 W) (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          (ce x').op.toLoc πp.op.toLoc (πp ≫ ce x').op.toLoc rfl)).app x').symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T' =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x') hW') ≪≫
        (𝒳.X.toSchPseudofunctor.map (πa ≫ ce xa).op.toLoc).toFunctor.mapIso
          (asIso eA.hom) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
          f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc
          rfl)).app
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        eqToIso (congrArg (fun q : W ⟶ T =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW) ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
            ((𝒳.X.toSchPseudofunctor.map
              (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm))).hom ≫
      eqToHom (congrArg ((ψ.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
            (((schemeStack A.U).toSchPseudofunctor.map (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
          (((schemeStack A.U).toSchPseudofunctor.map (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
          HodgeAtoms.Stack.pt_injective (Category.id_comp ((πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≫
      ((Cat.Hom.toNatIso (ψ.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom ≫
      eqToHom (congrArg (fun r : W ⟶ T =>
        (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj
          ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW.symm) ≫
      (𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc
        ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app
          ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ?_ ?_
  ·
    erw [hcmpAnat]
    erw [hθtrans]
    erw [← Category.assoc (((Cat.Hom.toNatIso (ψ.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) (eqToHom (congrArg (fun r : W ⟶ T => (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW.symm)) ((𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))]
    rw [@hψTrans _ _ (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((πa ≫ ce xa) ≫ f) hW.symm (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)]
    simp only [Category.assoc]
    rw [hψcomp]

    simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc]
    erw [Category.assoc ((θ _).hom) (eqToHom _) _]
    erw [eqToHom_trans_assoc]
    exact rfl
  ·
    erw [hcmpAnat]
    erw [hθtrans]
    erw [← Category.assoc (((Cat.Hom.toNatIso (ψ.naturality (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)).hom) (eqToHom (congrArg (fun r : W ⟶ T => (𝒴.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hW.symm)) ((𝒴.X.toSchPseudofunctor.mapComp' f.op.toLoc (πa ≫ ce xa).op.toLoc ((πa ≫ ce xa) ≫ f).op.toLoc rfl).hom.toNatTrans.app ((ψ.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))]
    rw [@hψTrans _ _ (πx ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ((πa ≫ ce xa) ≫ f) hW.symm (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)]
    simp only [Category.assoc]
    rw [hψcomp]

    simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc]

end HodgeAtoms.Stack.StacksBridge
