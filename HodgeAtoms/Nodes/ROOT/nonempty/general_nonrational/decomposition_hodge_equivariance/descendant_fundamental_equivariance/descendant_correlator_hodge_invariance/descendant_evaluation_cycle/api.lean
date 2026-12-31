module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.evaluation_image_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_vanishing_image_dim_le
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped BigOperators TensorProduct DirectSum

namespace HodgeAtoms

/-- The Chow class of dimension `k` on `M = M_{0,n}(Y, β)` obtained by pushing the psi-power
caps onto the virtual class. Written out as in the definition of `descendantEvaluationCycle`;
this is the term whose evaluation pushforward gives the descendant evaluation cycle. -/
def descendantPsiCapClass
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℤ) :
    rationalChowGroup (stableMapDMRealization Y n β).X k := by
  let M := stableMapDMRealization Y n β
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M := ⟨hMdm, hMsep, hMft⟩
  choose U hU π σ iM jM iU eU hcomparison using stableMapMarkedCotangentLines Y n β hMdm
  obtain ⟨_, _, _, _, _, hmark⟩ := hcomparison
  let cap (i : Fin n) (m : ℤ) :
      rationalChowGroup M.X m →ₗ[ℚ] rationalChowGroup M.X (m - 1) := by
    let LComm := stackSectionCotangentModule hMdm hU π (σ i)
    letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} LComm := (hmark i).2.2
    let comparison := (structureSheafComparison M.X).inv
    let L := (SheafOfModules.restrictScalars.{1} comparison).obj LComm
    letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} L :=
      isInvertible_restrictScalars_of_isIso comparison LComm
    exact firstChernChowOperation M hM L m
  let markings := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  let classes := markings.foldl
    (fun (classes : ∀ m : ℤ, rationalChowGroup M.X m) i m => by
      simpa only [add_sub_cancel_right] using cap i (m + 1) (classes (m + 1)))
    (fun m => virtualFundamentalClass Y n β m)
  exact classes k

/-- Unfolding of the descendant evaluation cycle: the `lTensor` of the chosen stack/scheme
Chow comparison of the evaluation pushforward of the psi-capped virtual class. -/
theorem descendantEvaluationCycle_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let D : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3
    let Yn := schemePower Y.over n
    let hP := schemePower_projective_integral Y n
    let hS := stableMapDMRealization_properties.{0} Y n β
    let degree := D - ∑ i, (b i : ℤ)
    descendantEvaluationCycle Y n β b =
      LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
          ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 degree).choose.toAddMonoidHom.toIntLinearMap
        (chowProperPushforward ℂ degree
          ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
          (@schemeStackOver_dm_ft _ Yn hP.2.2.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2)
          (evaluationProductMorphism Y n β)
          (properDMStack_hom_isProper _ _ hS.2.2.2.2.2 (evaluationProductMorphism Y n β))
          (descendantPsiCapClass Y n β b degree)) := by
  unfold descendantEvaluationCycle descendantPsiCapClass
  rfl

/-- In degree zero with constant evaluations, the surviving degree of the capped virtual
class is larger than the dimension of `Y`, so every integral closed substack of the
stable-map stack has reduced image of dimension at most `dim Y < degree`; the capped
virtual class therefore pushes to zero in rational Chow groups and the descendant
evaluation cycle vanishes. -/
theorem descendantEvaluationCycle_eq_zero_of_image_dimension_le
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : 1 ≤ n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ)
    (hEvalConst : ∀ (ξ : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj
          ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩),
        ∃ y₀ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Y.over,
          ∀ i : Fin n,
            Over.homMk
              (ULift.down (ULiftHom.objDown.{1, 1}
                (((evaluationMorphisms Y n β i).app
                  ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).toFunctor.obj ξ))).as
              (eval_comp_structureMap Y n β _ ξ i) = y₀)
    [SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose
      Y.structureMap]
    [SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose
      Y.over.hom]
    (hD : 0 ≤ (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i, (b i : ℤ))
    (hdk : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) <
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i, (b i : ℤ)) :
    descendantEvaluationCycle Y n β b = 0 := by
  classical
  have hYnProps := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
  letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
  letI : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType (schemePower Y.over n).hom := hYnProps.2.2.2.1
  letI : IsSeparated (schemePower Y.over n).hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact (schemePower Y.over n).hom := hYnProps.2.2.2.2.2
  letI : (schemePower Y.over n).left.Over (Spec (.of ℂ)) :=
    ⟨(schemePower Y.over n).hom⟩
  letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    hYnProps.2.2.2.1
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ :=
    stableMapDMRealization_properties.{0} Y n β
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β) :=
    ⟨hMdm, hMsep, hMft⟩
  have hYn := schemeStackOver_dm_ft (schemePower Y.over n)
  have hEvProper := properDMStack_hom_isProper hM hYn hMprop
    (evaluationProductMorphism Y n β)
  have himage : ∀ W : IntegralSubstack.IntegralClosedSubstack
      (stableMapDMRealization Y n β),
      (Classical.choose (reducedImageFactorization hM hYn
        (evaluationProductMorphism Y n β) hEvProper W)).dimension ≤
        ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : WithBot ℕ∞) := by
    intro W
    exact evaluation_image_dimension_le Y n hn β
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose hEvalConst hM hYn
      hEvProper W
  unfold descendantEvaluationCycle
  dsimp only
  have hzero' : ∀ c : rationalChowGroup
      (stableMapDMRealization Y n β).X
      ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i, (b i : ℤ)),
      chowProperPushforward ℂ _ hM hYn (evaluationProductMorphism Y n β) hEvProper c = 0 :=
    fun c => chowProperPushforward_eq_zero_of_image_dimension_le _ _ hM hYn
      (evaluationProductMorphism Y n β) hEvProper _ _ hD hdk himage c
  rw [hzero']
  exact map_zero _

end HodgeAtoms
