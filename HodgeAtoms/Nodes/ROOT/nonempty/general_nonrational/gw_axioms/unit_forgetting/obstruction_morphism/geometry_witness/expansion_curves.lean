module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
open MarkedCurveSections

universe u

set_option backward.isDefEq.respectTransparency false in
theorem expansion_mapId_fst {S : Scheme.{0}} (n : ℕ) (T : Over S)
    (X : Family n T.left) :
    (familyHom (((prestableCurveStack n S).mapId ⟨op T⟩).hom.toNatTrans.app X)).left.hom =
      pullback.fst (familyOf X).space.hom.hom (yoneda.map (𝟙 T.left)) := by
  change (familyHom (((markedCurveStack n).mapId' (𝟙 (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)) rfl).hom.toNatTrans.app X)).left.hom = _
  erw [Pseudofunctor.mapId'_eq_mapId]
  let F := markedCurveFamilies.{0} n
  change (((ShrinkHoms.inverse (F.obj ⟨op T.left⟩)).map
    ((ShrinkHoms.functor (F.obj ⟨op T.left⟩)).map
      ((F.mapId ⟨op T.left⟩).hom.toNatTrans.app X))).hom.iso.hom.1.left).hom = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem expansion_mapComp_fst {S : Scheme.{0}} (n : ℕ) {T U V : Over S}
    (f : U ⟶ T) (g : V ⟶ U) (X : Family n T.left) :
    (familyHom (((prestableCurveStack n S).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app X)).left.hom ≫
      pullback.fst (familyOf (((markedCurveStack n).map f.left.op.toLoc).toFunctor.obj X)).space.hom.hom
        (yoneda.map g.left) ≫ pullback.fst (familyOf X).space.hom.hom (yoneda.map f.left) =
      pullback.fst (familyOf X).space.hom.hom (yoneda.map (g ≫ f).left) := by
  have e := familyHom_mapCompHom_fst n f.left g.left (g ≫ f).left rfl rfl X
  exact e

set_option backward.isDefEq.respectTransparency false in
theorem expansion_curve_mapId {S : Scheme.{0}} (n : ℕ) (T : Over S)
    (x : ((universalPrestableCurve.{0} n).over S).obj ⟨op T⟩) :
    ((((universalPrestableCurve.{0} n).over S).mapId ⟨op T⟩).hom.toNatTrans.app x).hom =
      ((prestableCurveStack n S).mapId ⟨op T⟩).hom.toNatTrans.app x.obj := by
  let a : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T.left⟩
  change (((curvePseudofunctor n).mapId' (𝟙 a) rfl).hom.toNatTrans.app x).hom =
    ((markedCurveStack n).mapId' (𝟙 a) rfl).hom.toNatTrans.app x.obj
  erw [Pseudofunctor.mapId'_eq_mapId, Pseudofunctor.mapId'_eq_mapId]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem expansion_curve_mapComp {S : Scheme.{0}} (n : ℕ) {T U V : Over S}
    (f : U ⟶ T) (g : V ⟶ U)
    (x : ((universalPrestableCurve.{0} n).over S).obj ⟨op T⟩) :
    ((((universalPrestableCurve.{0} n).over S).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x).hom =
      ((prestableCurveStack n S).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x.obj := by
  let i := f.left.op.toLoc
  let j := g.left.op.toLoc
  change (((curvePseudofunctor n).mapComp' i j (i ≫ j) rfl).hom.toNatTrans.app x).hom =
    ((markedCurveStack n).mapComp' i j (i ≫ j) rfl).hom.toNatTrans.app x.obj
  erw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp]
  rfl

end HodgeAtoms.Stack
