module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.transport_naturality
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.gluing.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512
set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

local notation "selfIso(" Y "," X ";" g ")" => @Iso.refl _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) g

set_option cleanup.letToHave false
/-- A chart agreement evaluated at the canonical section pair. -/
theorem chartPullbackSectionAgreement_top {Z : Scheme.{u}} (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X))
    (I : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X Z g N hN)
    (U : Charts X)
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M))
    (h : isChartPullbackSectionAgreement X g N hN M I U rU) :
    ∀ s : M.val.obj (op U.object),
      rU.hom.app (op ⊤) (ULift.up (I.hom.val.app (op U) s).down) =
      cast (etaleZariskiDirectImage_obj_eq_top U.U
        ((Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))).obj M) ⊤).symm
        (etaleSectionPullbackPub U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U) M
          U.object (TopChart U.U) (chartTopSectionPair X U) s) := by
  intro s
  obtain ⟨p, hp, hx⟩ := chartPullbackSectionAgreement_value X g N hN M I U rU h
  have he : p = chartTopSectionPair X U := by
    apply spSectionPair_ext (A := AlgSpace.ofScheme.obj U.U) (B := X) U.toX U.object (TopChart U.U) (s₁ := p) (s₂ := chartTopSectionPair X U)
    exact (eq_of_heq hp).trans (chartTopSectionPair_fst X U).symm
  subst p
  have hv := hx s s HEq.rfl
  have hpull := chartEtaleSectionTransport_eq_pub X M U (TopChart U.U) s (chartTopSectionPair X U)
  dsimp only [quasiCoherentPullbackSectionAtChart] at hv
  apply eq_of_heq
  refine hv.trans (hpull.symm.trans ?_)
  exact (cast_heq _ _).symm

end HodgeAtoms.Stack
