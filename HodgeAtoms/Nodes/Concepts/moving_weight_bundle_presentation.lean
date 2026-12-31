module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.def.stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Finite ordinary bundle realizations of the duals of all nonzero character
summands of a linearized term. The character is indexed before dualizing. -/
@[blueprint "moving_weight_bundle_presentation"]
structure MovingWeightBundlePresentation {S : Scheme.{u}} (r : ℕ)
    (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X)
    (H : DifferentialStackModules (OnBase F).X)
    (hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{u} (Fin r))) (OnBase F) hF)
      H) where
  characters : List (Fin r →₀ ℤ)
  distinct : characters.Nodup
  moving : 0 ∉ characters
  complete : ∀ χ, χ ≠ 0 → χ ∉ characters →
    Limits.IsZero (moduleWeightSubsheaf r F hF H hH lin (Multiplicative.ofAdd χ))
  bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule (OnBase F).X
  realization : ∀ χ, (SheafOfModules.restrictScalars (structureSheafComparison
    (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (bundle χ)) ≅
      (moduleWeightSubsheaf r F hF H hH lin (Multiplicative.ofAdd χ.val)).dual
  rank : {χ // χ ∈ characters} → ℕ
  hasRank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ

end HodgeAtoms.Stack
