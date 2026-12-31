module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

private def cellOfEq {X Y : StackInGroupoids.{u}} {g₁ g₂ : StackInGroupoids.Hom X Y}
    (h : g₁ = g₂) : Cell(X, Y; g₁, g₂) :=
  @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) g₁ g₂ h


private def nodalChartBaseLeg {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (V : NodalSchemeChart f)
    {T : Scheme.{u}} (k_V : T ⟶ V.curve) :
    Cell(schemeStack T, S; ((schemeStackMap k_V).vcomp V.toCurve).vcomp f,
      (schemeStackMap (k_V ≫ V.family)).vcomp V.toBase) :=
    (Pseudofunctor.StrongTrans.associator (schemeStackMap k_V) V.toCurve f) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap k_V) V.cartesian.comm ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap k_V) (schemeStackMap V.family) V.toBase).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (cellOfEq (schemeStackMap_comp_eq k_V V.family).symm) V.toBase

set_option backward.isDefEq.respectTransparency false in
private theorem nodalChartBaseLeg_app {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (V : NodalSchemeChart f)
    {T : Scheme.{u}} (k_V : T ⟶ V.curve) (R : Scheme.{u}) (q : R ⟶ T) :
    ((nodalChartBaseLeg V k_V).hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
      (V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app
        (((schemeStackMap k_V).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))) ≫
      (V.toBase.app ⟨op R⟩).toFunctor.map
        (Discrete.eqToHom (by
          change (((schemeStackMap V.family).app ⟨op R⟩).toFunctor.obj
            (((schemeStackMap k_V).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q)))).down.as =
            (((schemeStackMap (k_V ≫ V.family)).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))).down.as
          rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def]
          exact Category.assoc q k_V V.family)) := by

  let dV := ((cellOfEq (schemeStackMap_comp_eq k_V V.family).symm).hom.as.app ⟨op R⟩).toNatTrans.app
    (ULift.up (Discrete.mk q))
  change (𝟙 _ ≫ (V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app
    (((schemeStackMap k_V).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))) ≫
    𝟙 _ ≫ (V.toBase.app ⟨op R⟩).toFunctor.map dV) = _
  simp only [Category.id_comp]
  apply congrArg (_ ≫ ·)
  apply congrArg (V.toBase.app ⟨op R⟩).toFunctor.map
  exact Discrete.hom_eq

/-- Paste a test identification of curve maps with the chart squares to identify the base maps. -/
def baseCellOfCurveCell {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    {T : Scheme.{u}} (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    Cell(schemeStack T, S;
      (schemeStackMap (k_U ≫ U.family)).vcomp U.toBase,
      (schemeStackMap (k_V ≫ V.family)).vcomp V.toBase) :=
  (nodalChartBaseLeg U k_U).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e f ≪≫ nodalChartBaseLeg V k_V

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of `baseCellOfCurveCell` at `q : R ⟶ T`. -/
theorem baseCellOfCurveCell_app {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    {T : Scheme.{u}} (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    (R : Scheme.{u}) (q : R ⟶ T) :
    (U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app
        (((schemeStackMap k_U).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))) ≫
      (U.toBase.app ⟨op R⟩).toFunctor.map
        (Discrete.eqToHom (by
          change (((schemeStackMap U.family).app ⟨op R⟩).toFunctor.obj
            (((schemeStackMap k_U).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q)))).down.as =
            (((schemeStackMap (k_U ≫ U.family)).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))).down.as
          rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def]
          exact Category.assoc q k_U U.family)) ≫
      ((baseCellOfCurveCell U V k_U k_V e).hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
    (f.app ⟨op R⟩).toFunctor.map ((e.hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
      (V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app
        (((schemeStackMap k_V).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))) ≫
      (V.toBase.app ⟨op R⟩).toFunctor.map
        (Discrete.eqToHom (by
          change (((schemeStackMap V.family).app ⟨op R⟩).toFunctor.obj
            (((schemeStackMap k_V).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q)))).down.as =
            (((schemeStackMap (k_V ≫ V.family)).app ⟨op R⟩).toFunctor.obj (ULift.up (Discrete.mk q))).down.as
          rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def]
          exact Category.assoc q k_V V.family)) := by

  have hp : (nodalChartBaseLeg U k_U).hom ≫ (baseCellOfCurveCell U V k_U k_V e).hom =
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e f).hom ≫
        (nodalChartBaseLeg V k_V).hom := by
    simp only [baseCellOfCurveCell, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have h := congrArg (fun m => (m.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q))) hp
  change ((nodalChartBaseLeg U k_U).hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q)) ≫
      ((baseCellOfCurveCell U V k_U k_V e).hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q)) =
    (f.app ⟨op R⟩).toFunctor.map ((e.hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q))) ≫
      ((nodalChartBaseLeg V k_V).hom.as.app ⟨op R⟩).toNatTrans.app (ULift.up (Discrete.mk q)) at h
  rw [nodalChartBaseLeg_app, nodalChartBaseLeg_app, Category.assoc] at h
  exact h

end HodgeAtoms
