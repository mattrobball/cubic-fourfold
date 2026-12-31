module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public section
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction
theorem coneSpecialization_idealValue {U P : Scheme.{u}} (i : U ⟶ P)
    (M : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u+1} _ _ g
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    let Q := cotangentKernelInQuotientRing.{u + 1} g.structureMap
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE)
      (k : F.obj IE ≅ cotangentKernelInSourceRing.{u+1} g.structureMap)
      (m : G.obj IE ⟶ Q) (c : Q ≅ M),
      isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) →
      isChartCotangentKernelComparison i k → isChartConormalModuleMap i k m →
      isChartModulePullbackMap i i.ker.sheaf IE M rP model (m ≫ c.hom) →
      ∀ (x : Γ(i.ker.sheaf, ⊤))
        (v : (sectionPairPresheaf (schemeStackMap i) (OpenAt P ⊤) hP hU).obj (op (OpenAt U ⊤))),
        ∃ s : (cotangentKernelInSourceRing.{u+1} g.structureMap).val.obj (op (OpenAt U ⊤)),
          cotangentKernelSectionValue g.structureMap s =
            cotangentPulledBackRingSections g.geometric (𝟙 _) (dmSectionPairPoint (schemeStackMap i) hP hU v)
              (((Sheaf.moduleDirectImageRingMap (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism P)).hom.app
                (op (AsSmall.equiv.functor.obj ⊤))).hom
                (ULift.up (i.ker.sheafι.val.app (op ⊤) x))) ∧
          (c.hom.val.app (op (OpenAt U ⊤))).hom (cotangentKernelSectionClass g.structureMap s) =
            cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
              (model.hom.app (op ⊤) (ULift.up (i.pullbackSections i.ker.sheaf ⊤ x))) := by
  intro hP hU g A inverseImage F G IE Q rP k m c hE hk hm hpb x v
  let p := (exists_chartPullbackPoint i ⊤).choose
  have hp : p = dmSectionPairPoint (schemeStackMap i) hP hU v := by
    obtain ⟨v',hv'⟩ := dmSectionPairPoint_surjective (schemeStackMap i) hP hU _ _ p
    let a := Classical.choose (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiOpenPullback i)
    have h : v' = v := by
      have hh : (a.hom.app ⊤).app (op (OpenAt U ⊤)) v' =
          (a.hom.app ⊤).app (op (OpenAt U ⊤)) v := isSubterminal_chartOpen U ⊤ _ _
      exact (((a.app ⊤).app (op (OpenAt U ⊤))).hom_inv_id_apply v').symm.trans
        ((congrArg ((a.inv.app ⊤).app (op (OpenAt U ⊤))) hh).trans
          (((a.app ⊤).app (op (OpenAt U ⊤))).hom_inv_id_apply v))
    exact hv'.symm.trans (congrArg _ h)
  let t := cast (etaleZariskiDirectImage_obj_eq_top P IE ⊤) (rP.hom.app (op ⊤) (ULift.up x))
  refine ⟨k.hom.val.app _ (modulePullbackPointValue inverseImage IE p t), ?_, ?_⟩
  · exact (cotangentKernelValue_of_isChartCotangentKernelComparison i rP k hE hk ⊤ x p).trans
      (congrArg (fun q => cotangentPulledBackRingSections g.geometric (𝟙 _) q _) hp)
  · have hcl := cotangentKernelClass_of_isChartConormalModuleMap i k m hm p t
    exact (congrArg (c.hom.val.app (op (OpenAt U ⊤))) hcl.symm).trans
      (chartPullbackPoint_model_canonical i i.ker.sheaf IE M rP model (m ≫ c.hom) hpb ⊤ x)
end HodgeAtoms.Stack
