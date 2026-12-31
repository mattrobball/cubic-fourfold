module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.realization.api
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
set_option cleanup.letToHave false in
/-- On a chart, a map of étale modules acts on the Zariski models via the map
on the two pulled-back modules, even when their base schemes differ. -/
theorem traceKernel_chart_transport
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
    let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
    let V := op (AsSmall.equiv.functor.obj (⊤ : U.U.Opens))
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z' g' N' hN')
      (s : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N).val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M))
      (s' : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u').obj N').val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M')),
      isChartPullbackSectionAgreement X g N hN M e U s →
      isChartPullbackSectionAgreement X g' N' hN' M' e' U s' →
      ∀ (x : (L.obj M).val.obj (op U)),
        s'.hom.app (op ⊤) (ULift.up
          (e'.hom.val.app (op U) ((L.map w).val.app (op U) x)).down) =
          ((Sheaf.moduleDirectImage ε).map b).val.app V
            (s.hom.app (op ⊤) (ULift.up (e.hom.val.app (op U) x).down)) := by
  intro hX RX u u' H b L ε V e e' s s' h h' x
  obtain ⟨p, hp, hx⟩ := chartPullbackSectionAgreement_value X g N hN M e U s h
  obtain ⟨p', hp', hx'⟩ := chartPullbackSectionAgreement_value X g' N' hN' M' e' U s' h'
  have hpq : p = p' := by
    have hfst := eq_of_heq (hp.trans hp'.symm)
    obtain ⟨φ, σ⟩ := p
    obtain ⟨ψ, τ⟩ := p'
    change φ = ψ at hfst
    subst ψ
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro Q
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext z
    exact Subsingleton.elim _ _
  subst p'
  have val := HEq.symm (hx x x HEq.rfl)
  have val' := hx' (w.val.app (op U.object) x) ((L.map w).val.app (op U) x) HEq.rfl
  have tr := chartEtaleSectionTransport_map X w U _ x p
  dsimp only at tr
  rw [eq_of_heq val] at tr
  have trans₁ := HEq.trans val' (heq_of_eq tr)
  exact eq_of_heq trans₁

set_option cleanup.letToHave false in
/-- Read the conjugated coefficient morphism on a chart by applying the inverse target model. -/
theorem traceKernel_chart_transport_inv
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
    let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
    let V := op (AsSmall.equiv.functor.obj (⊤ : U.U.Opens))
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z' g' N' hN')
      (s : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N).val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M))
      (s' : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u').obj N').val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M')),
      isChartPullbackSectionAgreement X g N hN M e U s →
      isChartPullbackSectionAgreement X g' N' hN' M' e' U s' →
      ∀ (z : Γ((Scheme.Modules.pullback u).obj N, ⊤)),
        ((e.inv ≫ L.map w ≫ e'.hom).val.app (op U) (ULift.up z)).down =
          (s'.inv.app (op ⊤) (((Sheaf.moduleDirectImage ε).map b).val.app V
            (s.hom.app (op ⊤) (ULift.up z)))).down := by
  intro hX RX u u' H b L ε V e e' s s' h h' z
  let x := e.inv.val.app (op U) (ULift.up z)
  have hx : (e.hom.val.app (op U) x).down = z :=
    congrArg (fun k => (k.val.app (op U) (ULift.up z)).down) e.inv_hom_id
  have ht := traceKernel_chart_transport X g g' hN hN' w U e e' s s' h h' x
  rw [hx] at ht
  rw [← ht]
  let y := e'.hom.val.app (op U) ((L.map w).val.app (op U) x)
  exact (congrArg (fun k => (k.app (op ⊤) (ULift.up y.down)).down) s'.hom_inv_id).symm

end HodgeAtoms.Stack
