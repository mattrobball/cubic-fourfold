module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_bundle.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- The marked cotangent module is the étale realization of a rank-one bundle. -/
theorem qrrFlowGRRCotangentExists (A : SmoothProjectiveComplexVariety)
    (a : ℕ) (d : H₂(A)) (i : Fin a) :
    ∃ L, QrrFlowGRRCotangentBundle A a d i L := by
  let hM := (stableMapDMRealization_dm A a d).1
  let p := chosenStableMapMarkedCotangentPresentation A a d hM
  obtain ⟨L, hr, ⟨e⟩⟩ := stackFiniteLocallyFree_ofEtale_rank_one hM
    (stableMapPsiPowerCotangentModule A a d hM p i)
  rw [stableMapPsiPowerCotangentModule_def] at e
  obtain ⟨c, _⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison M(A,a,d).X) (stackSectionCotangentModule hM p.hU p.π (p.σ i))
  refine ⟨L, (QrrFlowGRRCotangentBundle_iff A a d i L).2 ?_⟩
  exact ⟨hr, ⟨(SheafOfModules.restrictScalars (structureSheafComparison M(A,a,d).X).hom).mapIso e ≪≫ c⟩⟩

end HodgeAtoms
