module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.twisting_trivial_on_chart.coordinate_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.twisting_trivial_on_chart.dual_trivial

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory BigOperators

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- On `V = bundleTotalSpace`, `j^* (taut.twisting)` has small étale realization isomorphic to
`SheafOfModules.unit (structureSheaf V.X.toSchPseudofunctor)`. -/
theorem projectiveCompletionTwisting_pullback_toEtale_iso_unit {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (hV : IsDeligneMumford (bundleTotalSpace (W := X) hX bundle).X) :
    let V := bundleTotalSpace (W := X) hX bundle
    let P := (projectiveCompletionProjPair X hX E bundle.rank_eq).1
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX E bundle.rank_eq)
    let taut := projectiveCompletionTaut X hX E bundle.rank_eq
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback j.left taut.twisting) ≅
      SheafOfModules.unit (structureSheaf V.X.toSchPseudofunctor)) := by
  intro V P j taut
  have h := stackFiniteLocallyFree_pullback_dual_toEtale_iso_unit hV
    (projectiveCompletionGraphMap X hX E bundle.rank_eq bundle).left
    (projectiveCompletionAffineChartIncl X hX E bundle.rank_eq).left
    (projectiveCompletionProjPair X hX E bundle.rank_eq).2.left taut.line
    (projectiveCompletionCoordA X hX E bundle.rank_eq)
    (projectiveCompletionCoordA_pullback_affineChart_isIso X hX E bundle.rank_eq)
  have ht : stackFiniteLocallyFree_dual taut.line = taut.twisting :=
    (congrArg stackFiniteLocallyFree_dual taut.line_eq).trans taut.twisting_eq.symm
  rw [ht] at h
  exact h

end HodgeAtoms.Stack
