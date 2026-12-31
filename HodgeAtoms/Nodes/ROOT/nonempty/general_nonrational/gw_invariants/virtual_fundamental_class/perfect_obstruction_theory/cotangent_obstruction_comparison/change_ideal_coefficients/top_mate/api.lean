module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.conormal_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open HodgeAtoms.SchemeEtaleZariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "TopValue" P:arg z:arg =>
  ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : (P).Opens)))).hom (ULift.up z)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A single point on the top chart evaluates the native pullback unit
on every realized global section. -/
theorem chartPullback_top_mate {U P : Scheme.{u}} (i : U ⟶ P)
    (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (Struct P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (Struct U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U B) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let chartP := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let Gₛ := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
      chartP.v chartP.isEtale
    let chartU := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U
      chartU.v chartU.isEtale
    ∀ m : (Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B,
      isChartModulePullbackMap i N A B rP rU m →
      ∃ p : (g.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
            (yoneda.obj (Gₛ.obj ⊤)))).obj.obj (op (Gₓ.obj ⊤)),
        ∀ s : Γ(N, ⊤),
          cast (etaleZariskiDirectImage_obj_eq_top U B ⊤) (rU.hom.app (op ⊤) (ULift.up (i.pullbackSections N ⊤ s))) =
            m.val.app (op (Gₓ.obj ⊤))
              (modulePullbackPointValue g A p (cast (etaleZariskiDirectImage_obj_eq_top P A ⊤) (rP.hom.app (op ⊤) (ULift.up s)))) := by
  intro hP hU g chartP Gₛ chartU Gₓ m h

  let c := Classical.choose (schemeEtaleZariskiOpenPullback i)
  let q : (sectionPairPresheaf (schemeStackMap i) (OpenAt P ⊤) hP hU).obj
      (op (OpenAt U ⊤)) := ((c.inv.app ⊤).app (op (OpenAt U ⊤))) (𝟙 (OpenAt U ⊤))
  refine ⟨(sectionPairsToEtaleInverseImage hP hU (schemeStackMap i) (OpenAt P ⊤)).hom.app
    (op (OpenAt U ⊤)) q, fun s => ?_⟩
  let x := rP.hom.app (op ⊤) (ULift.up s)
  let y := cast (etaleZariskiDirectImage_obj_eq_top P A ⊤) x
  have h₁ := chartPullback_mate_section i N A B rP rU m h ⊤ s
  have h₂ := chartMateSection_top_eq_eval i A B m y
  have h₃ := etaleSectionPullbackPub_eq_pointValue (schemeStackMap i) hP hU A
    (OpenAt P ⊤) (OpenAt U ⊤) q y
  rw [Scheme.Hom.pullbackSections_apply, Scheme.Modules.Hom.app_apply]
  refine Eq.trans (congrArg (cast (etaleZariskiDirectImage_obj_eq_top U B ⊤)) h₁) ?_
  refine Eq.trans ?_ (h₂.trans (congrArg (fun z => m.val.app (op (OpenAt U ⊤)) z) h₃))
  exact congrArg _ (congrArg _ (cast_eq _ _).symm)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The realization of the unit of an ideal generator has the expected
ambient kernel value on the top open. -/
theorem chartConormal_unit_top {U P : Scheme.{u}} (i : U ⟶ P)
    (hi : IsSquareZeroThickening i) :
    let g := Morph i
    let A := (Sheaf.ringedInverseImage g.geometric).obj (Struct P)
    let v : RingedToposMorphism (Struct P) A := ⟨g.geometric, 𝟙 A⟩
    let I := (normalChartEtaleModule P).obj i.ker.sheaf
    let a := (cotangentSquareZeroKernel_existsUnique g.structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    ∀ (l : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf U (comparisonIdeal i))
      (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
          schemeEtaleZariskiModulePresheaf P I)
      (k : (Sheaf.modulePullback.{u+1} _ _ v).obj I ≅ cotangentKernelInSourceRing.{u+1} g.structureMap)
      (m : (Sheaf.modulePullback.{u+1} _ _ g).obj I ⟶ comparisonIdeal i),
      isChartEtaleModuleComparison P i.ker.sheaf I r (𝟙 _) →
      isChartCotangentKernelComparison i k →
      isChartConormalModuleMap i k m →
      isChartModulePullbackMap i i.ker.sheaf I (comparisonIdeal i) r l m →
      ∀ s : Γ(i.ker.sheaf, ⊤),
      ∃ p : (g.geometric.L.obj ((presheafToSheaf (Jet P) (Type (u+1))).obj
          (yoneda.obj (OpenAt P ⊤)))).obj.obj (op (OpenAt U ⊤)),
        a.val.app (op (OpenAt U ⊤))
          (cast (etaleZariskiDirectImage_obj_eq_top U (comparisonIdeal i) ⊤)
            (l.hom.app (op ⊤) (ULift.up (i.pullbackSections i.ker.sheaf ⊤ s)))) =
          cotangentPulledBackRingSections g.geometric (𝟙 A) p
            (TopValue P (i.ker.sheafι.app ⊤ s)) := by
  intro g A v I a l r k m hr hk hm hl s
  obtain ⟨p, hp⟩ := chartPullback_top_mate i i.ker.sheaf I (comparisonIdeal i) r l m hl
  have hc := cotangentKernelClass_of_isChartConormalModuleMap i k m hm p
    (cast (etaleZariskiDirectImage_obj_eq_top P I ⊤) (r.hom.app (op ⊤) (ULift.up s)))
  refine ⟨p, ?_⟩
  exact (congrArg (fun z => a.val.app (op (OpenAt U ⊤)) z) ((hp s).trans hc)).trans
    (chartConormalSection_kernel i hi r k hr hk s p)

end HodgeAtoms.Stack
