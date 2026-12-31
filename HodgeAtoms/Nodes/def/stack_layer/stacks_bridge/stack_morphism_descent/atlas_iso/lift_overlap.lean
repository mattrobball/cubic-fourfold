module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.lift_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.compare_iso.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Overlap identity for the comparison isomorphisms: the lift isomorphism composed with
the comparison isomorphism for `f₂` equals the comparison isomorphism for `f₁`, up to the
stated point transports. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent.atlas_iso.lift_overlap"]
theorem atlasLiftOverlap {S : Scheme.{u}} {𝒳 : StackOver S}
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
    {W : Scheme.{u}} (f₁ f₂ : W ⟶ cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) (h : f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) = f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) :
    atlasLiftIso A (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) f₁ f₂ h ≪≫
                (atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
                  ((Cat.Hom.toNatIso (A.map.naturality (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
                  f₂ (𝟙 W)
                  (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                      (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc f₂.op.toLoc (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
                    ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                      ((𝒳.X.toSchPseudofunctor.map (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) ≪≫
                eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                  (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                      (((schemeStack A.U).toSchPseudofunctor.map
                        (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
                    HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) =
              (atlasCompareIso A (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
                ((Cat.Hom.toNatIso (A.map.naturality (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc)).app (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
                f₁ (𝟙 W)
                (((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp'
                    (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc f₁.op.toLoc (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc rfl)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
                  ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
                    ((𝒳.X.toSchPseudofunctor.map (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm)) ≪≫
              eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.obj
                    (((schemeStack A.U).toSchPseudofunctor.map
                      (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
                  (((schemeStack A.U).toSchPseudofunctor.map
                    (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) from
                  HodgeAtoms.Stack.pt_injective (Category.id_comp ((f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≫ s)))) ≪≫
              eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
                (show ((schemeStack A.U).toSchPseudofunctor.map (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
                  ((schemeStack A.U).toSchPseudofunctor.map (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) from
                  HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) h))) := by
  -- The suffix of the comparison for `g : W ⟶ T` depends on `g` only through the
  -- stated transports: for `g₁ = g₂` it is the same up to those transports.
  have hW : ∀ (g₁ g₂ : W ⟶ T) (hh : g₁ = g₂),
      eqToIso (congrArg (fun q : W ⟶ T =>
        (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) hh) ≪≫
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
          ((𝒳.X.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm ≪≫
        ((𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (A.map.naturality g₂.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨g₂ ≫ s⟩⟩)).symm =
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op W)))).app
          ((𝒳.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))).symm ≪≫
        ((𝒳.X.toSchPseudofunctor.map (𝟙 W).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (A.map.naturality g₁.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫
        ((Cat.Hom.toNatIso (A.map.naturality (𝟙 W).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨g₁ ≫ s⟩⟩)).symm ≪≫
      eqToIso (congrArg ((A.map.app (.mk (op W))).toFunctor.obj)
        (show ((schemeStack A.U).toSchPseudofunctor.map
            g₁.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map
            g₂.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩) from
          HodgeAtoms.Stack.pt_injective (congrArg (· ≫ s) hh))) := by
    intro g₁ g₂ hh
    subst hh
    simp only [eqToIso_refl, Iso.refl_trans]
    rw (config := { transparency := .default }) [eqToIso_refl, Iso.trans_refl]
    rfl
  rw [atlasLiftIso_eq]
  rw (config := { transparency := .default }) [atlasCompareIso_eq, atlasCompareIso_eq,
    atlasCompareIso_eq, Pseudofunctor.mapComp'_eq_mapComp,
    Pseudofunctor.mapComp'_eq_mapComp]
  repeat rw (config := { transparency := .default }) [Iso.trans_assoc]
  repeat rw (config := { transparency := .default }) [Functor.mapIso_symm]
  repeat rw (config := { transparency := .default }) [Iso.symm_self_id_assoc]
  repeat rw (config := { transparency := .default }) [Iso.self_symm_id_assoc]
  repeat rw (config := { transparency := .default }) [Iso.refl_trans]
  repeat rw (config := { transparency := .default }) [Iso.trans_refl]
  exact congrArg (fun t => ((Cat.Hom.toNatIso (A.map.naturality f₁.op.toLoc)).app (show ULift.{u + 1} (Discrete (cov ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) ⟶ A.U)) from ⟨⟨cs ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))⟩⟩)) ≪≫ (𝒳.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.mapIso (cε ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) ≪≫ ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).op.toLoc f₁.op.toLoc)).app ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))).symm ≪≫ t) (hW (f₁ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)))
    (f₂ ≫ ce ((A.map.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) h)

end HodgeAtoms.Stack.StacksBridge
