module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The counit chain in signed dual data is the double of the counit square
after identifying the pulled back double with the double of the pullback. -/
theorem TwoTermDualData.counitChain_eq
  {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : Sheaf.RingedToposMorphism R S)
    [(Sheaf.modulePullback R S g).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} (d : M ⟶ G)
    (a : TwoTermDualData R S g d)
    (c : (Sheaf.modulePullback R S g).mapArrow.obj (Arrow.mk ((Sheaf.moduleDirectImage g).map d)) ⟶ Arrow.mk d)
    (hl : c.left = (Sheaf.modulePullbackDirectImageCounit R S g).app M)
    (hr : c.right = (Sheaf.modulePullbackDirectImageCounit R S g).app G) :
    a.counitChain =
      (cochainDoubleFunctorMapComplexIso (Sheaf.modulePullback R S g) (-1)).inv.app
        (Arrow.mk ((Sheaf.moduleDirectImage g).map d)) ≫
      (cochainDoubleFunctor _ (-1)).map c := by
  have h := cochainDoubleFunctorMapComplexIso_inv_f (Sheaf.modulePullback R S g) (-1)
    (Arrow.mk ((Sheaf.moduleDirectImage g).map d))
  apply HomologicalComplex.to_double_hom_ext (hi₀₁ := show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
  · have e := a.counitChain_neg_one.trans hl.symm
    rw [HomologicalComplex.comp_f, h.1, cochainDoubleFunctor_map_f0]
    dsimp only [Functor.mapArrow, Arrow.mk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← e]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  · have e := a.counitChain_zero.trans hr.symm
    erw [HomologicalComplex.comp_f, h.2, cochainDoubleFunctor_map_f1 (-1)]
    dsimp only [Functor.mapArrow, Arrow.mk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← e]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
end HodgeAtoms.Stack
