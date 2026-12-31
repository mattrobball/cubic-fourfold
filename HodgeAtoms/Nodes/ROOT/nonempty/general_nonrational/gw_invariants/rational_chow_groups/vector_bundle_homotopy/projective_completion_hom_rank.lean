module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionSectionSigma
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_to_etale_dual_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import Mathlib.CategoryTheory.NatIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The Hom-sheaf `F = Hom_{O_P}(O(-1), q^*E)` on the projective completion is finite locally
free and has étale rank `r`. -/
@[blueprint "projective_completion_hom_rank"]
theorem projectiveCompletion_hom_rank (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    let P : StackOver B := (projectiveCompletionProjPair X hX.1 E hE).1
    let F := projectiveCompletionHomSheaf X hX.1 E hE
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) F ∧
    EtaleModuleHasRank ((SheafOfModules.restrictScalars
      (structureSheafComparison P.X).inv).obj F) r := by
  intro P F
  let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E hE).2
  let taut := projectiveCompletionTaut X hX.1 E hE
  have hP : IsDeligneMumford P.X :=
    stackProjectiveBundle_isDeligneMumford hX.1 _ _
  -- Rank of the pullback of `E` along `q`.
  have hqE_pull : ∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (((stackFiniteLocallyFree_pullback q.left E).pullback y).rank t) = r := by
    intro y t
    have hreal := stackFiniteLocallyFree_pullback_pullback q.left E y
    have hrank := congrArg (fun G : FiniteLocallyFreeSheaf y.base => G.rank t) hreal
    exact hrank.trans (hE ((Pseudofunctor.CoGrothendieck.map q.left).obj y) t)
  -- Finite locally free over the structure sheaf, via frames of the right rank.
  have hFLF_of_rank : ∀ (M : StackFiniteLocallyFreeModule P.X) (ρ : ℕ),
      (∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
        (M.pullback y).rank t = ρ) →
      SheafOfModules.isFiniteLocallyFree (structureSheaf P.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale M) := by
    intro M ρ hM
    obtain ⟨qq, hq, hrank⟩ :=
      (stackFiniteLocallyFree_toEtale_hasRank hP M ρ hM).exists_frames
    haveI : qq.IsLocallyFreeData := hq
    haveI : qq.IsFiniteType := by
      constructor
      intro i
      have hf : Finite (qq.generators i).I := Finite.of_equiv (Fin ρ) (hrank i).some.symm
      exact ⟨hf⟩
    exact ⟨qq.isLocallyFree, qq.isFinitePresentation⟩
  have hlineFLF : SheafOfModules.isFiniteLocallyFree
      (structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale taut.line) :=
    hFLF_of_rank taut.line 1 taut.line_rank_eq
  have hqEFLF : SheafOfModules.isFiniteLocallyFree
      (structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left E)) :=
    hFLF_of_rank _ r hqE_pull
  let toComm := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
  let fromComm := SheafOfModules.restrictScalars (structureSheafComparison P.X).inv
  let L_et := toComm.obj (stackFiniteLocallyFree_toEtale taut.line)
  let qE_et := toComm.obj
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left E))
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts P.X hP
  have hlineComm : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) L_et :=
    restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison P.X) _ hlineFLF
  have hqEComm : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) qE_et :=
    restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison P.X) _ hqEFLF
  have hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing P.X.toSchPseudofunctor)) F :=
    SheafOfModules.isFiniteLocallyFree_ihom L_et hlineComm hqEComm
  refine ⟨hF, ?_⟩
  -- Rank of the tensor module `q^*E ⊗ L^∨`.
  have htwist : taut.twisting = stackFiniteLocallyFree_dual taut.line := by
    rw [taut.twisting_eq, taut.line_eq]
  have hdual_pull : ∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (((stackFiniteLocallyFree_dual taut.line).pullback y).rank t) = 1 := by
    intro y t
    have h1 : ((stackFiniteLocallyFree_dual taut.line).pullback y) =
        (taut.line.pullback y).dual := by
      rw [← htwist]
      exact taut.twisting_pullback_eq y
    rw [h1]
    exact (FiniteLocallyFreeSheaf.rank_dual_apply (taut.line.pullback y) t).trans
      (taut.line_rank_eq y t)
  have hTensor_rank : ∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (((stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E)
        (stackFiniteLocallyFree_dual taut.line)).pullback y).rank t) = r := by
    intro y t
    exact (FiniteLocallyFreeSheaf.rank_tensor_apply _ _ t).trans
      ((congrArg₂ (· * ·) (hqE_pull y t) (hdual_pull y t)).trans (mul_one r))
  have hrankTensor : EtaleModuleHasRank
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E)
          (stackFiniteLocallyFree_dual taut.line))) r :=
    stackFiniteLocallyFree_toEtale_hasRank hP _ r hTensor_rank
  -- The isomorphism over the structure sheaf identifying the two presentations.
  obtain ⟨eTensor⟩ := stackFiniteLocallyFree_toEtale_tensor hP
    (stackFiniteLocallyFree_pullback q.left E) (stackFiniteLocallyFree_dual taut.line)
  obtain ⟨eDual⟩ := stackFiniteLocallyFree_toEtale_dual_iso hP taut.line
    taut.line_rank_eq
  have eDualComm : toComm.obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual taut.line)) ≅
      SheafOfModules.dual.{1} L_et := by
    refine toComm.mapIso eDual ≪≫ ?_
    exact Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison P.X).hom (structureSheafComparison P.X).inv
      (structureSheafComparison P.X).hom_inv_id _
  haveI : IsIso (TauCeti.dualTensorIhom L_et) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
      (structureSheafCommRing P.X.toSchPseudofunctor) L_et hlineComm
  have eDT : (SheafOfModules.dual.{1} L_et) ⊗ qE_et ≅ F := by
    refine ⟨(TauCeti.dualTensorIhom L_et).app qE_et,
      (inv (TauCeti.dualTensorIhom L_et)).app qE_et, ?_, ?_⟩
    · show (TauCeti.dualTensorIhom L_et).app qE_et ≫
        (inv (TauCeti.dualTensorIhom L_et)).app qE_et = 𝟙 _
      rw [← NatTrans.comp_app, CategoryTheory.IsIso.hom_inv_id]
      rfl
    · show (inv (TauCeti.dualTensorIhom L_et)).app qE_et ≫
        (TauCeti.dualTensorIhom L_et).app qE_et = 𝟙 _
      rw [← NatTrans.comp_app, CategoryTheory.IsIso.inv_hom_id]
      rfl
  have eComm : TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing P.X.toSchPseudofunctor) qE_et
        (toComm.obj (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_dual taut.line))) ≅
      (SheafOfModules.dual.{1} L_et) ⊗ qE_et :=
    TauCeti.SheafOfModules.tensorProductCongrRight
      (structureSheafCommRing P.X.toSchPseudofunctor) eDualComm ≪≫
    (TauCeti.SheafOfModules.tensorProductIso
      (structureSheafCommRing P.X.toSchPseudofunctor) qE_et
      (SheafOfModules.dual.{1} L_et) ≪≫
    (SheafOfModules.tensorUnderlyingIso qE_et (SheafOfModules.dual.{1} L_et)).symm) ≪≫
    BraidedCategory.braiding _ _
  have eFinal : fromComm.obj F ≅
      stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E)
          (stackFiniteLocallyFree_dual taut.line)) :=
    fromComm.mapIso eDT.symm ≪≫ fromComm.mapIso eComm.symm ≪≫ eTensor.symm
  obtain ⟨qq, hq, hrank⟩ := hrankTensor.exists_frames
  exact EtaleModuleHasRank.intro (qq.ofIso eFinal.symm)
    { isIso := by
        have hmain : ∀ i : qq.I, IsIso ((qq.ofIso eFinal.symm).generators i).π := by
          intro i
          haveI : Epi ((SheafOfModules.overFunctor
            (structureSheaf P.X.toSchPseudofunctor) (qq.X i)).mapIso
            eFinal.symm).hom := by
            rw [Functor.mapIso_hom]
            infer_instance
          erw [SheafOfModules.LocalGeneratorsData.ofIso_generators,
            SheafOfModules.GeneratingSections.ofEpi_π]
          refine IsIso.comp_isIso' (hq.isIso i) ?_
          erw [Functor.mapIso_hom]
          exact inferInstanceAs (IsIso ((SheafOfModules.overFunctor
            (structureSheaf P.X.toSchPseudofunctor) (qq.X i)).map
            eFinal.symm.hom))
        exact hmain }
    (fun i => hrank i)

end HodgeAtoms.Stack