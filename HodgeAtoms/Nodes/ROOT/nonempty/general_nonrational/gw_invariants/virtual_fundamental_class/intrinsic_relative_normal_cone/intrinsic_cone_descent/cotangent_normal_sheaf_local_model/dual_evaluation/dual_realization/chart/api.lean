module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.adjoint

/-! # The signed dual map of a chart and maps of complexes into the conormal complex -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- Let `θ` be the signed dual map of a chart, from the two-term complex of the dual of `d` to the
derived dual of the pullback of the two-term complex of the direct image of `d`. For a map of
complexes `f` from `A` to the latter complex, `θ` followed by the dual of the pullback of `f` is
computed by the realization of the derived dual for `A`, precomposed with the dual of the map
corresponding to `f` by adjunction. -/
theorem isSignedTwoTermDualMap_comp
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj
          ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
            (Arrow.mk ((Sheaf.moduleDirectImage vU).map dFl)))))),
      isSignedTwoTermDualMap U V R T vU dFl θ →
      ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vU dFl,
        ∀ (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf (R.over U))) ℤ)
          (f : A ⟶ (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
            (Arrow.mk ((Sheaf.moduleDirectImage vU).map dFl)))
          (β : (sheafCochainDual (T.over V)).obj (op
              ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj
                (Arrow.mk dFl))) ⟶
            ((Sheaf.modulePullback (R.over U) (T.over V) vU).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj ((sheafCochainDual (R.over U)).obj (op A))),
          β ≫ pullbackCochainDualComparison (R.over U) (T.over V) vU A =
              (sheafCochainDual (T.over V)).map
                (((Sheaf.modulePullback (R.over U) (T.over V) vU).mapHomologicalComplex
                  (ComplexShape.up ℤ)).map f ≫ Ξ.counitChain).op →
            θ ≫ Dslice.map (DerivedCategory.Q.map f).op =
              DerivedCategory.Q.map (Ξ.dualIso.inv ≫ β) ≫
                pullbackDualRealization (R.over U) (T.over V) vU A := by
  intro Dslice θ hθ
  let _ := derived_monoidal_structure (T.over V)
  let _ := (derivedSheafMonoidalClosed (T.over V)).some
  delta isSignedTwoTermDualMap at hθ
  obtain ⟨dualIso, counitChain, e, h₀, h₁, h₂, h₃, he, hθ⟩ := hθ
  refine ⟨⟨dualIso, counitChain, h₀, h₁, h₂, h₃⟩, fun A f β hβ => ?_⟩
  subst hθ
  exact evaluation_comp_pre_comparison (R.over U) (T.over V) vU counitChain dualIso.inv e he f β hβ

end HodgeAtoms.Stack
