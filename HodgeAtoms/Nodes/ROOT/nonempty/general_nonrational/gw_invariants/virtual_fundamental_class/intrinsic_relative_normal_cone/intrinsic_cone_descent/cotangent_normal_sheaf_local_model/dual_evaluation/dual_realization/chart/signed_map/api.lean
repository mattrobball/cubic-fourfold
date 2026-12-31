module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural

/-!
# The signed dual map in terms of the two-term dual data
-/

public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
  [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]

/-- The signed dual map of `d` is, for some two-term dual data of `d`, the composite of the identification of
the dual complexes, the evaluation map and the dual of the counit. -/
theorem isSignedTwoTermDualMap_exists_data {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G) :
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
        ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vU d,
          θ = DerivedCategory.Q.map Ξ.dualIso.inv ≫ derivedDualEvaluation (T.over V) Pfl ≫
            RHom.map ((Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
              DerivedCategory.Q.map Ξ.counitChain).op := by
  intro RHom Dslice Pet Pfl θ hθ
  delta isSignedTwoTermDualMap at hθ
  obtain ⟨dualIso, counitChain, e, h₀, h₁, h₂, h₃, he, hθ⟩ := hθ
  refine ⟨⟨dualIso, counitChain, h₀, h₁, h₂, h₃⟩, hθ.trans ?_⟩
  exact congrArg (fun e' => DerivedCategory.Q.map dualIso.inv ≫ e' ≫
    RHom.map ((Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
      DerivedCategory.Q.map counitChain).op)
    (isDerivedCochainDualEvaluation_unique (T.over V) Pfl e _ he
      (isDerivedCochainDualEvaluation_derivedDualEvaluation (T.over V) Pfl))

/-- For two-term dual data of `d`, the composite of the identification of the dual complexes, the evaluation map
and the dual of the counit is the signed dual map of `d`. -/
theorem isSignedTwoTermDualMap_of_data {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G) :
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
    ∀ (Ξ : TwoTermDualData (R.over U) (T.over V) vU d)
      (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj Pet)))
      (_ : θ = DerivedCategory.Q.map Ξ.dualIso.inv ≫ derivedDualEvaluation (T.over V) Pfl ≫
            RHom.map ((Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
              DerivedCategory.Q.map Ξ.counitChain).op),
      isSignedTwoTermDualMap U V R T vU d θ := by
  intro RHom Dslice Pet Pfl Ξ θ hθ
  delta isSignedTwoTermDualMap
  refine ⟨Ξ.dualIso, Ξ.counitChain, derivedDualEvaluation (T.over V) Pfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ξ.dualIso_zero
  · exact Ξ.dualIso_one
  · exact Ξ.counitChain_neg_one
  · exact Ξ.counitChain_zero
  · exact isDerivedCochainDualEvaluation_derivedDualEvaluation (T.over V) Pfl
  · exact hθ

end HodgeAtoms.Stack
