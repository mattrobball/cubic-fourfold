module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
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



/-- The underlying comparison on sections over the top open preserves their values. -/
theorem chartZariskiSection_value (U : Scheme.{u})
    (C : DifferentialStackModules (schemeStack U)) :
    let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    let V := op (AsSmall.equiv.functor.obj (⊤ : U.Opens))
    let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying ε)
    ∀ t : (schemeEtaleZariskiModulePresheaf U C).obj (op ⊤), HEq ((D.hom.app C).hom.app V t) t := by
  intro ε V D t
  have hh := directImage_underlying_app ε _ C (𝟙 _) (W := V.unop) t
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
  exact heq_of_eq hh

/-- In a realization on one chart, a lifted Zariski section is the transported
étale section at the specified comparison pair. -/
theorem chartPullbackSectionAgreement_value
    {Z : Scheme.{u}} (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X))
    (e : ((restrictModuleToSchemeCharts X).obj M : SheafOfModules.{u + 1} (O X)) ≅
      quasiCoherentPullback X Z g N hN)
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        (dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M)) (h : isChartPullbackSectionAgreement X g N hN M e U rU) :
  let hX := algebraicSpace_isDeligneMumford X
  let hU := SDM U.U
  let chartU := ((schemeEtaleComparisonFunctor U.U).obj (Scheme.Etale.mk (𝟙 U.U))).object
  let GU : U.U.Opens ⥤ AlgebraicSpaceEtaleObject
      ((schemeStack U.U).toSchPseudofunctor) :=
    zariskiRestrictionSiteFunctor (schemeStack U.U).toSchPseudofunctor U.U
      chartU.v chartU.isEtale
  ∃ pTop : ((sectionPairFunctor U.toX hX hU).obj U.object).obj.obj (op (GU.obj ⊤)),
    HEq pTop.1 (AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom ≫ U.chart.inv) ∧
    ∀ (s : M.val.obj (op U.object))
      (s' : ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)),
      HEq s s' →
      HEq (rU.hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U
        (e.hom.val.app (op U) s'))) (chartEtaleSectionTransport X M U (GU.obj ⊤) s pTop) := by
  intro hX hU chartU GU
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p, hp, ?_⟩
  intro t t' ht
  have hv := chartZariskiSection_value U.U
    (dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M)
    (rU.hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U (e.hom.val.app (op U) t')))
  exact hv.symm.trans (hx t t' ht)

set_option cleanup.letToHave false in
/-- On a single scheme chart the comparison of sections transports a map of
Zariski models into the given map on the pulled back modules. -/
theorem chartPullbackSectionAgreement_map
    {Z : Scheme.{u}} (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    {N N' : Z.Modules} (v : N ⟶ N') (hN : N.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
    {M M' : DifferentialStackModules (ofAlgSpace X)} (w : M ⟶ M')
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)) :
    let hX := algebraicSpace_isDeligneMumford X
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let u := schemeChartToBase U (algebraicSpaceStackMap g)
    let H := modulePullback.{u+1} RX (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U.U)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U.U)) U.toX hX (SDM U.U))
    let b : dmModulePullbackObj hX (SDM U.U) U.toX M ⟶
      dmModulePullbackObj hX (SDM U.U) U.toX M' := H.map w
    let L := restrictModuleToSchemeCharts X
    let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
    let V := op (AsSmall.equiv.functor.obj (⊤ : U.U.Opens))
    ∀ (e : L.obj M ≅ quasiCoherentPullback X Z g N hN)
      (e' : L.obj M' ≅ quasiCoherentPullback X Z g N' hN')
      (s : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N).val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M))
      (s' : uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback u).obj N').val ≅ schemeEtaleZariskiModulePresheaf U.U (dmModulePullbackObj hX (SDM U.U) U.toX M')),
      isChartPullbackSectionAgreement X g N hN M e U s →
      isChartPullbackSectionAgreement X g N' hN' M' e' U s' →
      (∀ z : Γ((Scheme.Modules.pullback u).obj N, ⊤),
        ((Sheaf.moduleDirectImage ε).map b).val.app V (s.hom.app (op ⊤) (ULift.up z)) =
          s'.hom.app (op ⊤) (ULift.up (((Scheme.Modules.pullback u).map v).app ⊤ z))) →
      ∀ (x : (L.obj M).val.obj (op U)),
        (e'.hom.val.app (op U) ((L.map w).val.app (op U) x)).down =
          ((Scheme.Modules.pullback u).map v).app ⊤ (e.hom.val.app (op U) x).down := by
  intro hX RX u H b L ε V e e' s s' h h' rel x
  obtain ⟨p, hp, hx⟩ := chartPullbackSectionAgreement_value X g N hN M e U s h
  obtain ⟨p', hp', hx'⟩ := chartPullbackSectionAgreement_value X g N' hN' M' e' U s' h'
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
  let y' := quasiCoherentPullbackSectionAtChart X Z g N' hN' U
    (e'.hom.val.app (op U) ((L.map w).val.app (op U) x))
  let z := ULift.up.{u+1} (((Scheme.Modules.pullback u).map v).app ⊤ (e.hom.val.app (op U) x).down)
  have step := eq_of_heq trans₁
  have hrel := rel (e.hom.val.app (op U) x).down
  have he := step.trans hrel
  have undo (t : (uliftModulePresheaf.{u+1} U.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback u).obj N').val).obj (op ⊤)) :
      s'.inv.app (op ⊤) (s'.hom.app (op ⊤) t) = t :=
    congrArg (fun k => k.app (op ⊤) t) s'.hom_inv_id
  exact congrArg ULift.down (((undo y').symm.trans (congrArg
    (fun t => s'.inv.app (op ⊤) t) he)).trans (undo z))
end HodgeAtoms.Stack
