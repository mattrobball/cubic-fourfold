module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.splits_at_good_pairs

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.pullback_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "étale[" N "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj (stackFiniteLocallyFree_toEtale N)

/-- The mixed pullback of the two-term moving complex lies in the triangle with the prescribed
degree zero and shifted degree minus one terms. -/
theorem GoodPairTorsorFrame.exists_moving_triangle
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp D.fixed.stack D.fixed.action).X)
    (Y : AffineEquivariantDMStack k 1) (b : Y.action.action ⟶ D.fixed.action.action)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) 1 v d)
    (hM : IsDeligneMumford (a.mixed (qMap Y)).X)
    (hF : IsDeligneMumford (a.mixed (qMap D.fixed)).X)
    (dF : étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap D.fixed)).left
          (stackFiniteLocallyFree_dual N₁)] ⟶
        étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap D.fixed)).left
          (stackFiniteLocallyFree_dual N₀)]) :
    let P₀ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left (stackFiniteLocallyFree_dual
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₀))]
    let P₁ : DifferentialStackModules (a.mixed (qMap Y)).X :=
      étale[stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback (a.toQuotient (qMap Y)).left
        (stackFiniteLocallyFree_pullback (equivariantQuotientMap Y D.fixed b) N₁))]
    ∃ (K : DerivedCategory (DifferentialStackModules (a.mixed (qMap Y)).X))
      (u : dmDegreeZero P₀ ⟶ K) (v : K ⟶ (dmDegreeZero P₁)⟦(1 : ℤ)⟧)
      (d : (dmDegreeZero P₁)⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero P₀)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk u v d ∈ distTriang _),
      Nonempty (K ≅ (dmStackDerivedPullback (a.mixedMap Y D.fixed b).left hF hM).obj
        (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) dF (by decide)))) := by
  intro P₀ P₁
  let X := (a.mixed (qMap D.fixed)).X
  let M := (a.mixed (qMap Y)).X
  let f := (a.mixedMap Y D.fixed b).left
  let q := (a.toQuotient (qMap D.fixed)).left
  let t := (a.toQuotient (qMap Y)).left
  let j := equivariantQuotientMap Y D.fixed b
  have fl : ∀ E : StackFiniteLocallyFreeModule X,
      SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)) étale[E] := by
    intro E
    have := etaleSite_hasPullbacks X.toSchPseudofunctor
    obtain ⟨data, hl, hf⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hF E
    exact restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison X)
      (stackFiniteLocallyFree_toEtale E) ⟨data.isLocallyFree, data.isFinitePresentation⟩
  obtain ⟨cell⟩ := (a.mixedMap_isTwoCartesian Y D.fixed b).twoCell
  have cmp : ∀ N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp D.fixed.stack D.fixed.action).X,
      Nonempty ((dmModulePullback f hF hM).obj
        étale[stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_dual N)] ≅
        étale[stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_pullback j N))]) := by
    intro N
    obtain ⟨e⟩ := pullback_two_carrier_iso f q t j cell.symm (stackFiniteLocallyFree_dual N)
    obtain ⟨i⟩ := stackFiniteLocallyFree_pullback_dual_carrierIso j N
    have := stackFiniteLocallyFree_etalePullbackComparison_iso f hF hM
      (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_dual N))
    rw [dmModulePullback_def]
    exact ⟨asIso (stackFiniteLocallyFree_etalePullbackComparison f hF hM
      (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_dual N))) ≪≫
      (SheafOfModules.restrictScalars (structureSheafComparison M).hom).mapIso
        (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
          (e ≪≫ stackFiniteLocallyFree_pullbackCarrierIso t i))⟩
  obtain ⟨e₀⟩ := cmp N₀
  obtain ⟨e₁⟩ := cmp N₁
  obtain ⟨z⟩ := stackFiniteLocallyFree_pullback_dual_carrierIso t (stackFiniteLocallyFree_pullback j N₁)
  exact double_pullback_triangle f hF hM dF (fl _) (fl _)
    (e₁ ≪≫ (SheafOfModules.restrictScalars (structureSheafComparison M).hom).mapIso
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso z)) e₀

end HodgeAtoms
