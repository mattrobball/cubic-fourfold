module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent_unique.candidate
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- Pullback stability of the transported atlas component: pulling `atlasBetaIso` back
along `f : W ⟶ V` gives, up to the composition and `ψ`-naturality comparisons, the
transport at the pulled-back lift. Step of
`def.stack_layer.stacks_bridge.stack_morphism_descent_unique`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_morphism_descent_unique.pullback"]
theorem atlasBetaIso_pullback_hom {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (F : 𝒳.X.toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
    (ηF : Pseudofunctor.StrongTrans.Modification (A.map.vcomp F) ψ)
    (hηF : ∀ (T : Scheme.{u})
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((ηF.app (.mk (op T))).toNatTrans.app a))
    {T V W : Scheme.{u}} (e : V ⟶ T) (f : W ⟶ V)
    {x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))}
    {a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op V))}
    (ε : (A.map.app (.mk (op V))).toFunctor.obj a ≅
      (𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x) :
    (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
        (by rfl)).hom.toNatTrans.app ((F.app (.mk (op T))).toFunctor.obj x) ≫
      (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (atlasBetaIso A ψ F ηF hηF e ε).hom =
    (atlasBetaIso A ψ F ηF hηF (f ≫ e)
      (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
          (f ≫ e).op.toLoc (by rfl))).app x).symm)).hom ≫
      ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom := by
  -- The modification-naturality component of `ηF` at `f`, composed with the
  -- naturality of the composite transformation.
  have hmod : (ηF.app (.mk (op W))).toNatTrans.app
        (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom =
      (F.app (.mk (op W))).toFunctor.map
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a).hom ≫
        ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((A.map.app (.mk (op V))).toFunctor.obj a)).hom ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((ηF.app (.mk (op V))).toNatTrans.app a) := by
    have hnat := congrArg (fun τ => τ.toNatTrans.app a) (ηF.naturality f.op.toLoc)
    have hvcomp : ((A.map.vcomp F).naturality f.op.toLoc).hom.toNatTrans.app a =
        (F.app (.mk (op W))).toFunctor.map
            ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a).hom ≫
          ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
            ((A.map.app (.mk (op V))).toFunctor.obj a)).hom :=
      CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app A.map F
        f.op.toLoc a
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
    rw [hvcomp] at hnat
    simp only [Category.assoc] at hnat
    exact hnat
  have hεinv : (((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a) ≪≫
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso ε ≪≫
        ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
          (f ≫ e).op.toLoc (by rfl))).app x).symm).inv =
      ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
          (f ≫ e).op.toLoc (by rfl))).app x).hom ≫
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ε.inv ≫
        ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a).inv := by
    simp [Iso.trans_inv]
  have hFcomp : ((Cat.Hom.toNatIso (F.naturality (f ≫ e).op.toLoc)).app x).inv =
      (𝒴.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc (f ≫ e).op.toLoc
          (by rfl)).hom.toNatTrans.app ((F.app (.mk (op T))).toFunctor.obj x) ≫
        (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (F.naturality e.op.toLoc)).app x).inv ≫
        ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)).inv ≫
        (F.app (.mk (op W))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc (by rfl))).app x).inv :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp'_inv_app F e.op.toLoc
      f.op.toLoc (f ≫ e).op.toLoc (by rfl) x
  have hnatε : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (t : (F.app (.mk (op W))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op V))).toFunctor.obj a)) ⟶ Z),
      ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)).inv ≫
        (F.app (.mk (op W))).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ε.inv) ≫ t =
      (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((F.app (.mk (op V))).toFunctor.map ε.inv) ≫
        ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((A.map.app (.mk (op V))).toFunctor.obj a)).inv ≫ t := by
    intro Z t
    have h : ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)).inv ≫
        (F.app (.mk (op W))).toFunctor.map
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ε.inv) =
      (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((F.app (.mk (op V))).toFunctor.map ε.inv) ≫
        ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
          ((A.map.app (.mk (op V))).toFunctor.obj a)).inv :=
      ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).inv.naturality ε.inv).symm
    simp only [← Category.assoc]
    rw [h]
  have hcancel : ∀ {Z : 𝒴.X.toSchPseudofunctor.obj (.mk (op W))}
        (t : (F.app (.mk (op W))).toFunctor.obj
          ((𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((𝒳.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj x)) ⟶ Z),
      (F.app (.mk (op W))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc (by rfl))).app x).inv ≫
        (F.app (.mk (op W))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp' e.op.toLoc f.op.toLoc
            (f ≫ e).op.toLoc (by rfl))).app x).hom ≫ t = t := by
    intro Z t
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have htail : ((Cat.Hom.toNatIso (F.naturality f.op.toLoc)).app
        ((A.map.app (.mk (op V))).toFunctor.obj a)).inv ≫
        (F.app (.mk (op W))).toFunctor.map
          ((Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app a).inv ≫
        (ηF.app (.mk (op W))).toNatTrans.app
          (((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a) ≫
        ((Cat.Hom.toNatIso (ψ.naturality f.op.toLoc)).app a).hom =
      (𝒴.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((ηF.app (.mk (op V))).toNatTrans.app a) := by
    simp only [hmod, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [atlasBetaIso_hom, atlasBetaIso_hom, hεinv, hFcomp]
  simp only [Functor.map_comp, Category.assoc, hcancel, hnatε, htail]

end HodgeAtoms.Stack.StacksBridge
