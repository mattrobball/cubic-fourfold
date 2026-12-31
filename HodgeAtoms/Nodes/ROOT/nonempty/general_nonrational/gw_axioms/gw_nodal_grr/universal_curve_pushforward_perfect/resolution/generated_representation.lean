module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.generated_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.realize_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.geometric_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.fibre_model

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

open Opposite Limits

/-- A generated target bundle with locally free push-pull admits a single
constant-rank Cartesian representative over the entire stable-map stack. -/
theorem exists_pushPull_generated_representation
    (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (F : ModEt[schemeStack Y.scheme])
    (hF : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType)
    (hP : SheafOfModules.isFiniteLocallyFree (Oet[(stableMapDMRealization Y n β).X])
      (U.pushPull hM F)) :
    ∃ (ρ : ℕ) (E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X),
      (∀ (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), (E.pullback x).rank t = ρ) ∧
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull hM F) := by
  obtain ⟨r, A, ⟨e⟩, hgen⟩ := exists_fixedRank_generated_model Y.scheme F hF hg
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  let : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint Y.over) :=
    @ComplexPoint.secondCountableTopology Y.over _ _
      (SmoothOfRelativeDimension.smooth hd.choose Y.over.hom)
  let X := TopCat.of (ComplexPoint Y.over)
  let c := algebraicVectorBundleFirstChernClass Y.over hd.choose r A
  let m : ℤ := r + (X.singularKronecker ℤ 2 ((cochainModelComparison ℤ X 2).hom c)).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison X 2 β)
  refine ⟨m.toNat, exists_stackFiniteLocallyFreeModule_etaleIso_of_geometric_rank
    hM (U.pushPull hM F) hP m.toNat ?_⟩
  intro K _ _ x N he t
  let u := projectiveBundlePoint (Y := (stableMapDMRealization Y n β).X) ⟨Spec (.of K), x⟩
  obtain ⟨g, ξ, hdeg, bc⟩ := universalCurvePushPull_geometricPoint Y n β U K u F hF hg
  obtain ⟨iN⟩ := he
  rw [dmModulePullback_def] at iN
  have h := rank_of_etale_fibre_model hM (M := U.pushPull hM F) u N iN
    ξ.of.obj.curve.toBase (ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom)
    A.obj e bc t
  have hr : (N.rank t : ℤ) = m :=
    (congrArg (fun a : ℕ => (a : ℤ)) h).trans (stableMap_fibre_finrank_eq Y n β r A hgen K g ξ hdeg)
  exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat hr)

end HodgeAtoms.Stack
