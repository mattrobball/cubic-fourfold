module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

/-! # Maps on total spaces of restricted marked families -/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The total-space map of a `mapComp'` comparison for marked curve families, followed by the
two first projections from the iterated pullback, is the first projection from the pullback
along the composite. -/
theorem familyHom_mapCompHom_fst (n : ℕ) {S U V : Scheme.{u}} (u : U ⟶ S) (f : V ⟶ U)
    (q : V ⟶ S) (hq : f ≫ u = q) (e : u.op.toLoc ≫ f.op.toLoc = q.op.toLoc)
    (X : MarkedCurveSections.Family n S) :
    (MarkedCurveSections.familyHom
        (((markedCurveStack.{u} n).mapComp' u.op.toLoc f.op.toLoc q.op.toLoc e).hom.toNatTrans.app X)).left.hom ≫
      (Limits.pullback.fst
        (MarkedCurveSections.familyOf (((markedCurveStack.{u} n).map u.op.toLoc).toFunctor.obj X)).space.hom.hom
        (yoneda.map f) ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map u)) =
    Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map q) := by
  subst hq
  have hId : (((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).hom = 𝟙 _) :=
    (markedCurveStack.{u} n).map₂_id (u.op.toLoc ≫ f.op.toLoc)
  change (MarkedCurveSections.familyHom
      ((((markedCurveStack.{u} n).map₂Iso (eqToIso e.symm)).hom ≫
        ((markedCurveStack.{u} n).mapComp u.op.toLoc f.op.toLoc).hom).toNatTrans.app X)).left.hom ≫
      _ ≫ _ = _
  rw [hId, Category.id_comp]
  let F := markedCurveFamilies.{u} n
  change ((((ShrinkHoms.inverse (F.obj ⟨op V⟩)).map ((ShrinkHoms.functor (F.obj ⟨op V⟩)).map
      ((F.mapComp u.op.toLoc f.op.toLoc).hom.toNatTrans.app X))).hom.iso.hom.1).left).hom ≫
    _ ≫ _ = _
  rw [shrinkHoms_inverse_map_functor_map]
  change (((MarkedCurveFamily.pullbackCompIso u f n).hom.app
      (MarkedCurveSections.familyOf X)).1.left).hom ≫ _ ≫ _ = _
  dsimp only [MarkedCurveFamily.pullbackCompIso, NatIso.ofComponents_hom_app,
    MarkedCurveFamily.homMk, Over.homMk_left]
  repeat (first | erw [Category.assoc] | erw [Limits.pullback.lift_fst_assoc] |
    erw [Limits.pullback.lift_fst])
  rfl

/-- The map on total spaces of the restriction along `g` of a morphism `f` of marked families,
followed by the first projection, is the first projection followed by the map of `f`. -/
theorem familyHom_restrict_fst (n : ℕ) {U V : Scheme.{u}} (g : V ⟶ U)
    {X Y : MarkedCurveSections.Family n U} (f : X ⟶ Y) :
    (MarkedCurveSections.familyHom
        (((markedCurveStack.{u} n).map g.op.toLoc).toFunctor.map f)).left.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf Y).space.hom.hom (yoneda.map g) =
    Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map g) ≫
      (MarkedCurveSections.familyHom f).left.hom := by
  let F := markedCurveFamilies.{u} n
  change ((((ShrinkHoms.inverse (F.obj ⟨op V⟩)).map ((ShrinkHoms.functor (F.obj ⟨op V⟩)).map
    ((F.map g.op.toLoc).toFunctor.map ((ShrinkHoms.inverse (F.obj ⟨op U⟩)).map f)))).hom.iso.hom.1).left).hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf Y).space.hom.hom (yoneda.map g) = _
  rw [shrinkHoms_inverse_map_functor_map]
  exact Limits.pullback.lift_fst _ _ _

end HodgeAtoms.Stack
