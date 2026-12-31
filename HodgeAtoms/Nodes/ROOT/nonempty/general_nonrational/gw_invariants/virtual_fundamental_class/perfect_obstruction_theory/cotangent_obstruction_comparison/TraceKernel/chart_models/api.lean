module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_pullback_point.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u
set_option backward.isDefEq.respectTransparency false

local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

/-- A realization on a chart uses the specified comparison morphism itself,
with the canonical composition cell and section agreement. -/
theorem traceKernel_chart_pullback_realization
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)))
    (modelZ : @Iso (PresheafOfModules.{u + 1} Z.ringCatSheaf.obj) _
      (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val)
      (schemeEtaleZariskiModulePresheaf Z A))
    (e : ((restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
          (dmModulePullbackObj (SDM Z) hP fP A)) : SheafOfModules.{u + 1} (O X)) ≅
      quasiCoherentPullback X Z g N hN)
    (he : isChartPullbackRealizationIso hP fP X r g eg N hN A modelZ e) :
  let hX := algebraicSpace_isDeligneMumford X
  let M : DifferentialStackModules (ofAlgSpace X) :=
    dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Z) hP fP A)
  ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
    let gU := schemeChartToBase U (algebraicSpaceStackMap g)
    let MU := dmModulePullbackObj hX (SDM U.U) U.toX M
    ∃ (eComp : Cell(schemeStack U.U, schemeStack Z;
        U.toX.vcomp (algebraicSpaceStackMap g), schemeStackMap gU))
      (rU : @Iso (PresheafOfModules.{u + 1} U.U.ringCatSheaf.obj) _
        (uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback gU).obj N).val)
        (schemeEtaleZariskiModulePresheaf U.U MU)),
      isChartPullbackSectionAgreement X g N hN M e U rU ∧
      let ι := inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U.U)
      ∃ m : (Sheaf.modulePullback.{u+1} _ _ ι).obj A ⟶ MU,
        HEq m (chartPullbackComparisonHom hP fP X r g eg A U.toX gU eComp) ∧
        isChartModulePullbackMap gU N A MU modelZ rU m ∧
        ∀ (W : Z.Opens) (hW : ⊤ ≤ gU ⁻¹ᵁ W),
        ∃ p : (ι.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack Z).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (OpenAt Z W)))).obj.obj (op (OpenAt U.U ⊤)),
        ∀ x : Γ(N,W),
        HEq (rU.hom.app (op ⊤) (ULift.up (gU.pullbackSectionsLE N W ⊤ hW x)))
          ((m.val.app (op (OpenAt U.U ⊤))).hom
            (modulePullbackPointValue ι A p
              (cast (etaleZariskiDirectImage_obj_eq_top Z A W) (modelZ.hom.app (op W) (ULift.up x))))) := by
  intro hX M U gU MU
  obtain ⟨c, s, ⟨m, hm, hs⟩, ha⟩ := he U
  refine ⟨c, s, ha, m, hm, hs, fun W hW => ?_⟩
  exact traceKernel_chart_pullback_point gU N A MU modelZ s m hs W ⊤ (le_antisymm hW le_top)

end HodgeAtoms.Stack
