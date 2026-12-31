module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.dualTruncation
import StacksFrontier.AlgebraicGeometry.Duality.KoszulGeneration.TruncationCriterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The two coefficient counits detect invertibility of the two-term counit. -/
theorem TwoTermDualData.isIso_counitChain
  {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : Sheaf.RingedToposMorphism R S)
    [(Sheaf.modulePullback R S g).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G}
    (Ξ : TwoTermDualData R S g d)
    (hM : IsIso ((Sheaf.modulePullbackDirectImageCounit R S g).app M))
    (hG : IsIso ((Sheaf.modulePullbackDirectImageCounit R S g).app G)) :
    IsIso Ξ.counitChain := by
  have components : ∀ i, IsIso (Ξ.counitChain.f i) := by
    intro i
    by_cases h : i = -1
    · subst i
      have hcomp := IsIso.of_isIso_fac_left Ξ.counitChain_neg_one
      exact IsIso.of_isIso_fac_right (h := Ξ.counitChain.f (-1) ≫
        (HomologicalComplex.doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) rfl
    by_cases k : i = 0
    · subst i
      have hne : (-1 : ℤ) ≠ 0 := by decide
      have hcomp := IsIso.of_isIso_fac_left Ξ.counitChain_zero
      exact IsIso.of_isIso_fac_right (h := Ξ.counitChain.f 0 ≫
        (HomologicalComplex.doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)
          hne).hom) rfl
    have rel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    have hsrc := (Sheaf.modulePullback R S g).map_isZero
      (HomologicalComplex.isZero_double_X ((Sheaf.moduleDirectImage g).map d) rel i h k)
    have htgt := HomologicalComplex.isZero_double_X d rel i h k
    exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
  [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]

set_option backward.isDefEq.respectTransparency false in
/-- Reduction of the signed comparison through degree one to ordinary
coefficient descent, the lower bound for the pullback comparison, and
the upper bound for derived evaluation on the flat site. -/
theorem isSignedTwoTermDualMap_homology {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vU).map d))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj Pet))),
      isSignedTwoTermDualMap U V R T vU d θ →
      IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).app M) →
      IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU).app G) →
      IsIso ((DerivedCategory.TStructure.t.truncGE (-1)).map
        ((Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet)) →
      IsIso ((DerivedCategory.TStructure.t.truncLE 1).map (derivedDualEvaluation (T.over V) Pfl)) →
      ∀ i : ℤ, i ≤ 1 → IsIso ((DerivedCategory.homologyFunctor _ i).map θ) := by
  let := derived_monoidal_structure (T.over V)
  let := derived_symmetric_monoidal_tensor (T.over V)
  let := (derivedSheafMonoidalClosed (T.over V)).some
  intro RHom Dslice Pet Pfl θ hθ hM hG hp he i hi
  obtain ⟨Ξ, rfl⟩ := isSignedTwoTermDualMap_exists_data U V R T vU d θ hθ
  let π := (Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet
  have hc := TwoTermDualData.isIso_counitChain (R.over U) (T.over V) vU Ξ hM hG
  have hb : IsIso ((DerivedCategory.TStructure.t.truncGE (-1)).map
      (π ≫ DerivedCategory.Q.map Ξ.counitChain)) := by
    rw [Functor.map_comp]
    infer_instance
  have hd := isIso_truncLE_dual_of_truncGE (dmStackDualRHomBounded (T.over V))
    (π ≫ DerivedCategory.Q.map Ξ.counitChain) 1 hb
  have h₁ := (Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap _ 1).mp hd i hi
  have h₂ := (Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap _ 1).mp he i hi
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
