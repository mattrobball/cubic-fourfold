module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_transfer
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_dual
import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationClopen
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
namespace HodgeAtoms
open QRR
open BettiWeil
open Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.WeilCohomology.WeilData

/-- The fundamental-class trace is unchanged by an isomorphism over the complex point. -/
theorem bigJFixed_iso_trace (X Z : SmoothProjectiveComplexVariety)
    (p : Z.over ⟶ X.over) [IsIso p.left] (a : CohomologyRing X) :
    cohomologyForm Z (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a) =
      cohomologyForm X a := by
  let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
  let O := fun V : SmoothProjectiveComplexVariety => OrdinaryCohomologyRing (ComplexPoint V.over) ℚ
  let ι := fun V : SmoothProjectiveComplexVariety => DirectSum.map (rationalToComplexCohomology (P V))
  let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
    show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
      ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
  have hnat {V V' : SmoothProjectiveComplexVariety} (f : V.over ⟶ V'.over) (v : O V') :
      pull f (ι V' v) = ι V (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom v) := by
    unfold pull ι
    ext n
    let p := complexAnalytification.map f
    show ((ordinaryCohomologyPullback ℂ p.hom).toLinearMap _) n =
      (DirectSum.map (rationalToComplexCohomology (P V))
        ((ordinaryCohomologyPullback ℚ p.hom).toLinearMap v)) n
    rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
    dsimp only
    exact rationalToComplexCohomology_naturality p n (v n)
  let obj (V : SmoothProjectiveComplexVariety) : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨V.over, inferInstanceAs (Smooth V.over.hom), stacksIsProjective_of_isProjective V.over.hom⟩
  let n (V : SmoothProjectiveComplexVariety) := TopologicalSpace.dim V.over.left
  have dim (V : SmoothProjectiveComplexVariety) : IsNonemptyEquidimensional (obj V) (n V) :=
    ⟨inferInstanceAs (Nonempty V.over.left),
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (n V) V.over.hom⟩
  have eq : n Z = n X := by
    have : SmoothOfRelativeDimension (n X) Z.over.hom := by
      rw [← Over.w p]
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension (n X)) p.left X.over.hom).mpr inferInstance
    exact SmoothOfRelativeDimension.dim_eq Z.over.hom _
  obtain ⟨c,hc,ht⟩ := trrBetti_trace
  let tr (V : SmoothProjectiveComplexVariety) := bettiWeil.toWeilData.traceProj (obj V) (n V) (dim V)
  have norm (V : SmoothProjectiveComplexVariety) (v : O V) :
      (tr V v : ℂ) = (c : ℂ) ^ n V * cohomologyForm V (ι V v) := by
    have t := ht (obj V) (n V) (dim V) v
    have s := qrrFlowGRRComplexTrace V 1 v
    dsimp only at s
    rw [rationalToComplexMap_one, one_mul, one_mul] at s
    have he := (rationalIntegration_eq_mixedKroneckerPairing V (n V) v).trans
      (mixedKroneckerPairing_rat_apply _ _ _ _)
    unfold tr ι P
    rw [t, Rat.cast_mul, Rat.cast_pow, s, he]
    rfl
  have iso (u : O X) :
      tr Z (ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom u) = tr X u := by
    let j : obj Z ⟶ obj X := ObjectProperty.homMk p
    have : IsIso j.hom.left := inferInstanceAs (IsIso p.left)
    let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
    have hh := traceProj_pull_of_isIso (W := bettiWeil.toWeilData)
      (hA := T.poincareDuality) (hB := T.kunneth) (hC := T.cycleClassAxiom)
      j (dim X) (eq ▸ dim Z : IsNonemptyEquidimensional (obj Z) (n X)) u
    rw [trrBetti_pull j] at hh
    unfold tr
    have unify (m : ℕ) (hm : IsNonemptyEquidimensional (obj Z) m) (he : m = n X) :
        bettiWeil.toWeilData.traceProj (obj Z) m hm =
        bettiWeil.toWeilData.traceProj (obj Z) (n X) (eq ▸ dim Z) := by
      subst m
      rfl
    rw [unify _ (dim Z) eq]
    exact hh
  change cohomologyForm Z (pull p a) = _
  have ha : a ∈ Submodule.span ℂ (Set.range (ι X)) := by
    rw [show _ = ⊤ from qrrFlowGRRComplexSpan X]
    trivial
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, i, j]
  | smul c a _ i => simp only [map_smul, i]
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    have hh := congrArg (fun t : ℚ => (t : ℂ)) (iso u)
    have ht' := (norm Z (ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom u)).symm.trans
      (hh.trans (norm X u))
    rw [eq] at ht'
    rw [hnat p]
    exact mul_left_cancel₀ (pow_ne_zero (n X) (show (c : ℂ) ≠ 0 by exact_mod_cast hc)) ht'
end HodgeAtoms
