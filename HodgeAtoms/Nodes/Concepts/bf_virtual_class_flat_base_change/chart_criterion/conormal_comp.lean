module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.normalChartConormalHom

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A property of a matching representative on the slice holds for the conormal map. -/
theorem NormalChartTransitivityData.conormalMap_of_matching
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (R.over U))} (d : M ⟶ G) :
    let E := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let res := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    letI : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI : res.Additive := ⟨by intros; rfl⟩
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := E)
    ∀ (t : NormalChartTransitivityData d (restrictEt.obj L))
      {T : Type w} {x : T} (_ : HEq x t.conormalMap)
      {P : ((res.mapDerivedCategory (C₂ := E)).obj L ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))) → Prop},
      (∃ f, HEq x f ∧ P f) → P t.conormalMap := by
  intro E res restrictEt t T x k P h
  obtain ⟨f, hf, hp⟩ := h
  exact (eq_of_heq (hf.symm.trans k)) ▸ hp

end HodgeAtoms.Stack
