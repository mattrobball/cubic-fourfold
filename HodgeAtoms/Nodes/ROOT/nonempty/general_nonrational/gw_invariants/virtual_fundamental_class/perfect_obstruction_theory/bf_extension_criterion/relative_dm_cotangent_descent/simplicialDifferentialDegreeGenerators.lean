module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.presheafCotangentWhiskerIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.CategoryTheory.Sites.Modules.RestrictionSheafTensor
import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

set_option backward.isDefEq.respectTransparency false in
/-- Sheafifying after restriction preserves the unit sections of presheaf modules. -/
@[blueprint "simplicial_differential_sheafification_restriction"]
private theorem simplicialDifferentialSheafificationRestriction
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : C ⥤ D) [F.IsContinuous J K] [F.IsCocontinuous J K]
    (S : Sheaf J RingCat.{u}) (R : Sheaf K RingCat.{u})
    (a : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    let P := PresheafOfModules.pushforward.{u} (F := F) (R := R.obj) (S := S.obj) a.hom
    let Q := SheafOfModules.pushforward.{u} (F := F) (J := J) (K := K) a
    let L := PresheafOfModules.sheafification.{u} (R := S) (𝟙 S.obj)
    let H := PresheafOfModules.sheafification.{u} (R := R) (𝟙 R.obj)
    ∃ e : P ⋙ L ≅ H ⋙ Q, ∀ (M : PresheafOfModules.{u} R.obj) (U : Cᵒᵖ)
      (x : M.obj (F.op.obj U)),
      (e.hom.app M).val.app U
        (((PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)).unit.app
          (P.obj M)).app U x) =
        ((PresheafOfModules.sheafificationAdjunction (R := R) (𝟙 R.obj)).unit.app M).app
          (F.op.obj U) x := by
  intro P Q L H
  let e : P ⋙ L ≅ H ⋙ Q := NatIso.ofComponents
    (fun M => Stacks.SheafOfModules.sheafificationRestrictScalarsPushforwardIso J K F S R a.hom M)
    (fun f => Stacks.SheafOfModules.sheafificationRestrictScalarsPushforwardIso_hom_naturality
      J K F S R a.hom f)
  refine ⟨e, ?_⟩
  intro M U x
  let A := PresheafOfModules.sheafificationAdjunction.{u} (R := S) (𝟙 S.obj)
  let B := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  let N := Q.obj (H.obj M)
  let μ : P.obj M ⟶ N.val := P.map (B.unit.app M)
  have h : A.unit.app (P.obj M) ≫
      (SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)).map
        (L.map μ ≫ A.counit.app N) = μ := by
    rw [Functor.map_comp, ← Category.assoc]
    erw [← A.unit.naturality μ, Category.assoc, A.right_triangle_components N, Category.comp_id, Functor.id_map]
  exact congrArg (fun t => t.app U x) h

set_option backward.isDefEq.respectTransparency false in
/-- The degree isomorphism on sheafified augmented differentials and its generator formula. -/
@[blueprint "simplicial_differential_degree_generators"]
theorem simplicialDifferentialDegreeGenerators
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    {A : Sheaf (SimplicialSpaceEtaleSite.topology D) CommRingCat.{u + 1}}
    (s : A ⟶ SimplicialSpaceEtaleSite.structureSheaf D)
    {An : Sheaf (etaleTopology (Level (D.obj n))) CommRingCat.{u + 1}}
    (sn : An ⟶ Ring (D.obj n)) (αn : (Incl D n).op ⋙ A.obj ≅ An.obj)
    (hsn : Functor.whiskerLeft (Incl D n).op s.hom ≫
      (simplicialDegreeStructureSheafIso (X := D) n).inv = αn.hom ≫ sn.hom) :
    let T := cotangentSimplicialModuleOfSheafMap.{u + 1} s
    let N := cotangentSimplicialModuleOfSheafMap.{u + 1} sn
    let B := SimplicialSpaceEtaleSite.structureSheaf D
    let βn := (simplicialDegreeStructureSheafIso (X := D) n).inv
    ∃ e : T ⋙ SimplicialSpaceEtaleSite.degreeModuleRestriction D n ≅ N,
      ∀ (m : ℕ) (W : Chart (D.obj n))
        (x : ((presheafCotangentAugmentedStages s.hom).obj
          (op (SimplexCategory.mk m))).left.right.obj (op ((Incl D n).obj W))),
        let j := op (SimplexCategory.mk m)
        let U := op ((Incl D n).obj W)
        let r := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app (T.obj j)
        (e.hom.app j).val.app (op W) (r.inv.val.app (op W)
          (cotangentSheafGenerator s m ((Incl D n).obj W) x)) =
          cotangentSheafGenerator sn m W
            ((PresheafPolynomial.stageEquiv sn.hom (op W) (m + 1)).symm
              (TauCeti.PolynomialResolution.map
                (B := @CommAlgCat.of (A.obj.obj U) _ (B.obj.obj U) _
                  (s.hom.app U).hom.toAlgebra)
                (C := @CommAlgCat.of (An.obj.obj (op W)) _ ((Ring (D.obj n)).obj.obj (op W)) _
                  (sn.hom.app (op W)).hom.toAlgebra)
                (αn.hom.app (op W)).hom (βn.app (op W)).hom (m + 1)
                (PresheafPolynomial.stageEquiv s.hom U (m + 1) x))) := by
  intro T N B βn
  let F := Incl D n
  let J := etaleTopology (Level (D.obj n))
  let R : Sheaf (SimplicialSpaceEtaleSite.topology D) RingCat.{u + 1} :=
    ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)
  let S : Sheaf J RingCat.{u + 1} := ringCatSheaf (Ring (D.obj n))
  let : F.IsContinuous J (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  let : F.IsCocontinuous J (SimplicialSpaceEtaleSite.topology D) :=
    degreeInclusion_isCocontinuous (D := D) (n := n)
  let SpComm := (F.sheafPushforwardContinuous CommRingCat.{u + 1} J
    (SimplicialSpaceEtaleSite.topology D)).obj (SimplicialSpaceEtaleSite.structureSheaf D)
  let Sp : Sheaf J RingCat.{u + 1} :=
    (F.sheafPushforwardContinuous RingCat.{u + 1} J
      (SimplicialSpaceEtaleSite.topology D)).obj R
  let φdeg : S ⟶ Sp :=
    (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
      (⟨(simplicialDegreeStructureSheafIso (X := D) n).hom⟩ :
        Ring (D.obj n) ⟶ SpComm)
  have hdeg : SimplicialSpaceEtaleSite.degreeModuleRestriction D n =
      SheafOfModules.pushforward (F := F) (J := J)
        (K := SimplicialSpaceEtaleSite.topology D) φdeg := by
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
  let P := PresheafOfModules.pushforward.{u + 1} (F := F) (R := R.obj) (S := S.obj) φdeg.hom
  let L := PresheafOfModules.sheafification.{u + 1} (R := S) (𝟙 S.obj)
  let H := PresheafOfModules.sheafification.{u + 1} (R := R) (𝟙 R.obj)
  let X := presheafCotangentSimplicialModule s.hom
  let Y := presheafCotangentSimplicialModule sn.hom
  obtain ⟨eRaw, heRaw⟩ := presheafCotangentSimplicialModule_whiskerIso_generator
    F s.hom sn.hom αn.hom βn hsn
  let b := Stacks.PullbackModel.toRingCat βn
  let c := Stacks.PullbackModel.toRingCat (simplicialDegreeStructureSheafIso (X := D) n).hom
  have h₂ : c ≫ b = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, Iso.hom_inv_id, Functor.whiskerRight_id']
  let eInv := Stacks.Sheaves.RingedPoint.presheafRestrictScalarsCompIsoId b c h₂
  let eP : X ⋙ P ≅ Y :=
    Functor.isoWhiskerRight eRaw (PresheafOfModules.restrictScalars c) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Y eInv ≪≫ Functor.rightUnitor _
  obtain ⟨eRest, heRest⟩ := simplicialDifferentialSheafificationRestriction F S R φdeg
  let e : T ⋙ SimplicialSpaceEtaleSite.degreeModuleRestriction D n ≅ N :=
    Functor.isoWhiskerLeft T (eqToIso hdeg) ≪≫ Functor.associator X H _ ≪≫
    Functor.isoWhiskerLeft X eRest.symm ≪≫ (Functor.associator X P L).symm ≪≫
    Functor.isoWhiskerRight eP L
  refine ⟨e, ?_⟩
  intro m W x j U r
  let y := PresheafCotangent.generator ((presheafCotangentAugmentedStages s.hom).obj j) U x
  let I := PresheafOfModules.sheafificationAdjunction.{u + 1} (R := S) (𝟙 S.obj)
  have hI := congrArg (fun t => t.app (op W) y) (I.unit.naturality (eP.hom.app j))
  have hR := heRest (X.obj j) (op W) y
  have hx := heRaw m (op W) x
  refine Eq.trans (congrArg (fun z => (e.hom.app j).val.app (op W)
    (r.inv.val.app (op W) z)) (cotangentSheafGenerator_eq s m (F.obj W) x)) ?_
  refine Eq.trans ?_ (cotangentSheafGenerator_eq sn m W _).symm
  refine Eq.trans ?_ (congrArg (fun z => (I.unit.app (Y.obj j)).app (op W) z) hx)
  refine Eq.trans ?_ hI.symm
  erw [← hR]
  have hc : (eRest.app (X.obj j)).hom ≫ r.inv ≫ e.hom.app j = L.map (eP.hom.app j) := by
    dsimp only [e, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom]
    erw [← Category.assoc r.inv, r.inv_hom_id, Category.id_comp, Category.id_comp,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.id_comp]
  exact congrArg (fun t => t.val.app (op W) ((I.unit.app (P.obj (X.obj j))).app (op W) y)) hc


end HodgeAtoms.Stack
