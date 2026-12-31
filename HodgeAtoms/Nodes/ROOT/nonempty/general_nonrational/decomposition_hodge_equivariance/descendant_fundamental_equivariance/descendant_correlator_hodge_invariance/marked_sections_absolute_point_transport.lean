module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.«def».stack_layer.two_fiber_product_naturality_map_iso

/-! # Transporting a point of a slice-extended family to all base changes -/

public section

open CategoryTheory Opposite Bicategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism between an object `ξ` of `M₀` over `T` and a point of `M` given by `h_T`
transports to all base changes of `ξ`, compatibly with further base change. -/
@[blueprint "marked_sections_absolute_point_transport"]
theorem exists_pointTransport_of_sliceData
    (S : Scheme.{0}) (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension M₀))
    (c : T ⟶ S) (ξ : M₀.obj ⟨op (Over.mk c)⟩)
    (h : (iM.app ⟨op (Over.mk c)⟩).toFunctor.obj ξ ≅
      (t.app ⟨op T⟩).toFunctor.obj ((⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩))) :
    ∃ ρ : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a),
      (iM.app ⟨op (Over.mk a)⟩).toFunctor.obj
          ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) ≅
        (t.app ⟨op W⟩).toFunctor.obj ((⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)),
      ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a) (V : Scheme.{0})
        (v : V ⟶ W) (ha' : (v ≫ g) ≫ c = v ≫ a),
        (iM.naturality (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).hom.toNatTrans.app
            ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) ≫
          ((sliceExtension M₀).map v.op.toLoc).toFunctor.map (ρ W a g ha).hom ≫
          (t.naturality v.op.toLoc).inv.toNatTrans.app
            ((⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)) =
        (iM.app ⟨op (Over.mk (v ≫ a))⟩).toFunctor.map
            ((M₀.mapComp (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc
              (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op.toLoc).inv.toNatTrans.app ξ) ≫
          (ρ V (v ≫ a) (v ≫ g) ha').hom := by
  have hsub : ∀ (W : Scheme.{0}) (y y' : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩),
      Subsingleton (y ⟶ y') := fun W y y' =>
    ⟨fun f g => Subsingleton.elim
      (α := (show ULift.{1} (Discrete ((yoneda.obj T).obj (op W))) from y).down ⟶
        (show ULift.{1} (Discrete ((yoneda.obj T).obj (op W))) from y').down) f g⟩
  -- the transport of `h` to the base change of `ξ` along `g`
  let x₀ : CategoricalPullback (iM.app ⟨op (Over.mk c)⟩).toFunctor
      (((Over.forget S).op.toPseudofunctor.whiskerLeft t).app ⟨op (Over.mk c)⟩).toFunctor :=
    ⟨ξ, (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩), h⟩
  have eg : ∀ (W : Scheme.{0}) (g : W ⟶ T),
      ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)) ≅ (⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩) := fun W g =>
    Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj T) (by
      change g ≫ 𝟙 T = g
      exact Category.comp_id g)
  let ρ : ∀ (W : Scheme.{0}) (a : W ⟶ S) (g : W ⟶ T) (ha : g ≫ c = a),
      (iM.app ⟨op (Over.mk a)⟩).toFunctor.obj
          ((M₀.map (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op.toLoc).toFunctor.obj ξ) ≅
        (t.app ⟨op W⟩).toFunctor.obj ((⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩)) := fun W a g ha =>
    TauCeti.Stack.twoFiberProduct.mapIso.{1, 0} iM
        ((Over.forget S).op.toPseudofunctor.whiskerLeft t)
        (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op x₀ ≪≫
      (t.app ⟨op W⟩).toFunctor.mapIso (eg W g)
  refine ⟨ρ, fun W a g ha V v ha' => ?_⟩
  refine (twoFiberProduct_naturality_mapIso iM ((Over.forget S).op.toPseudofunctor.whiskerLeft t)
    (Over.homMk g ha : Over.mk a ⟶ Over.mk c).op
    (Over.homMk v : Over.mk (v ≫ a) ⟶ Over.mk a).op x₀ _ (eg W g).hom).trans ?_
  refine congrArg _ ?_
  exact congrArg _ (congrArg (t.app ⟨op V⟩).toFunctor.map ((hsub V _ _).elim _ _))

end HodgeAtoms.Stack
