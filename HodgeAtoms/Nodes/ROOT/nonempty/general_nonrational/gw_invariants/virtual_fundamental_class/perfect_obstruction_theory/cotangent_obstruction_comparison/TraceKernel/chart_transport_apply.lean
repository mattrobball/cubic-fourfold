module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.mate_transport.api
public meta import HodgeAtoms.Blueprint.Attr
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
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
/-- On sections of a chart the conjugated map acts by the underlying étale
module map on the corresponding étale open. -/
theorem traceKernel_chart_transport_apply
    {Z Z' : Scheme.{u}} (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (g' : X ⟶ AlgSpace.ofScheme.obj Z') {N : Z.Modules} {N' : Z'.Modules} (hN : N.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
    {M M' : DifferentialStackModules (ofAlgSpace X)} (w : M ⟶ M')
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)) :
    let hX := algebraicSpace_isDeligneMumford X
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let u := schemeChartToBase U (algebraicSpaceStackMap g)
    let u' := schemeChartToBase U (algebraicSpaceStackMap g')
    let H := modulePullback.{u+1} RX (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U.U)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U.U)) U.toX hX (SDM U.U))
    let b : dmModulePullbackObj hX (SDM U.U) U.toX M ⟶
      dmModulePullbackObj hX (SDM U.U) U.toX M' := H.map w
    let L := restrictModuleToSchemeCharts X
    let _ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
    let _V := op (AsSmall.equiv.functor.obj (⊤ : U.U.Opens))
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z' g' N' hN')
      (s : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N).val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M))
      (s' : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u').obj N').val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M')),
      isChartPullbackSectionAgreement X g N hN M e U s →
      isChartPullbackSectionAgreement X g' N' hN' M' e' U s' →
      ∀ (z : Γ((Scheme.Modules.pullback u).obj N, ⊤)),
      ∀ x : (dmModulePullbackObj hX (SDM U.U) U.toX M).val.obj (op (OpenAt U.U ⊤)),
      HEq (s.hom.app (op ⊤) (ULift.up z)) x →
      cast (etaleZariskiDirectImage_obj_eq_top U.U _ ⊤)
        (s'.hom.app (op ⊤) (ULift.up ((e.inv ≫ L.map w ≫ e'.hom).val.app (op U) (ULift.up z)).down)) =
        (b.val.app (op (OpenAt U.U ⊤))).hom x := by
  intro hX RX u u' H b L ε V e e' s s' h h' z x hval
  let y := e.inv.val.app (op U) (ULift.up z)
  have hy : (e.hom.val.app (op U) y).down = z :=
    congrArg (fun k => (k.val.app (op U) (ULift.up z)).down) e.inv_hom_id
  have ht := traceKernel_chart_transport X g g' hN hN' w U e e' s s' h h' y
  rw [hy] at ht
  have hc := traceKernel_model_section_cast b ⊤ (s.hom.app (op ⊤) (ULift.up z))
  have hx : cast (etaleZariskiDirectImage_obj_eq_top U.U (dmModulePullbackObj hX (SDM U.U) U.toX M) ⊤)
      (s.hom.app (op ⊤) (ULift.up z)) = x :=
    eq_of_heq ((cast_heq _ _).trans hval)
  rw [hx] at hc
  exact (congrArg (cast (etaleZariskiDirectImage_obj_eq_top U.U
    (dmModulePullbackObj hX (SDM U.U) U.toX M') ⊤)) ht).trans hc

end HodgeAtoms.Stack
