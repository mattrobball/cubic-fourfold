module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.relative_cone_lift_projection_agrees.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An agreed triangle of chart lifts gives isomorphic normal fibre points. -/
@[blueprint "HodgeAtoms.Stack.coneNormalOver_chartChange_obj"]
theorem coneNormalOver_chartChange_obj
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X) {W : Scheme.{0}}
    {w : StackInGroupoids.Hom (schemeStack W) X}
    (b c : RelativeConeChartLift (p := p) w)
    (k : NormalSheafChartChange p coneSchemeMapComp b.chart c.chart)
    (h : b.map ≫ k.ambient.chartMap = c.map) (ha : RelativeConeLiftProjectionAgrees b c k h) :
    let l : RelativeConeChartLift (p := p) b.chart.toSource :=
      ⟨c.chart, k.ambient.chartMap, k.ambient.chartEtale, k.sourceCell.symm⟩
    ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (twoFibreProductStack π w).toSchPseudofunctor.obj T),
      Nonempty (((coneNormalOver π b ≫ coneNormalOver π l).app T).toFunctor.obj z ≅
        ((coneNormalOver π c).app T).toFunctor.obj z) := by
  obtain ⟨d,m,hm,e⟩ := c
  revert k
  intro (k : NormalSheafChartChange p coneSchemeMapComp b.chart d) h ha
  change b.map ≫ k.ambient.chartMap = m at h
  subst m
  intro l T z
  have comp {U : Scheme.{0}} {u : StackInGroupoids.Hom (schemeStack U) X}
      (a : RelativeConeChartLift (p := p) u) (y : (twoFibreProductStack π u).toSchPseudofunctor.obj T) :
      (((coneNormalOver π a).app T).toFunctor.obj y).iso.hom =
        y.iso.hom ≫ (a.overSource.inv.as.app T).toNatTrans.app y.snd := by
    change y.iso.hom ≫ (a.overSource.inv.as.app T).toNatTrans.app y.snd ≫ 𝟙 _ = _
    rw [Category.comp_id]
  let σ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (coneSchemeMapComp b.map k.ambient.chartMap) T)).app z.snd
  let c : RelativeConeChartLift (p := p) w := ⟨d, b.map ≫ k.ambient.chartMap, hm, e⟩
  let y := ((coneNormalOver π b).app T).toFunctor.obj z
  change Nonempty (((coneNormalOver π l).app T).toFunctor.obj y ≅
    ((coneNormalOver π c).app T).toFunctor.obj z)
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) σ.symm ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, comp, comp]
  have hy := comp b z
  change y.iso.hom = _ at hy
  rw [hy, Category.assoc, Category.assoc]
  apply congrArg (z.iso.hom ≫ ·)
  have he := (relativeConeLiftProjectionAgrees_iff _ _ _ _).mp ha
  have hc := congrArg (fun i => (i.inv.as.app T).toNatTrans.app z.snd) he
  simp only [Iso.trans_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Iso.symm_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_inv_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, eqToIso_refl, Iso.refl_inv,
    eqToHom_refl, Category.assoc] at hc
  change (b.overSource.inv.as.app T).toNatTrans.app z.snd ≫
    (k.sourceCell.hom.as.app T).toNatTrans.app (((schemeStackMap b.map).app T).toFunctor.obj z.snd) ≫
    𝟙 _ ≫ (d.toSource.app T).toFunctor.map σ.inv =
    (e.inv.as.app T).toNatTrans.app z.snd ≫
      (d.toSource.app T).toFunctor.map (𝟙 _) at hc
  rw [Category.id_comp, CategoryTheory.Functor.map_id] at hc
  exact (Category.comp_id ((e.inv.as.app T).toNatTrans.app z.snd)).symm.trans hc.symm

end HodgeAtoms.Stack
