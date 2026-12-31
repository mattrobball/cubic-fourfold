module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The signed dual identification of the conormal comparison is the
canonical one for the sheaf dual of a two-term complex. -/
theorem TwoTermDualData.dualIso_eq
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
    (h : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj
        (Arrow.mk d)).X i)) :
    a.dualIso = sheafCochainDualArrowIso S (Arrow.mk d) h := by
  apply Iso.ext
  apply HomologicalComplex.to_double_hom_ext (hi₀₁ := show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  · exact a.dualIso_zero.trans (sheafCochainDualArrowIso_hom_f_zero S (Arrow.mk d) h).symm
  · exact a.dualIso_one.trans (sheafCochainDualArrowIso_hom_f_one S (Arrow.mk d) h).symm

end HodgeAtoms.Stack
