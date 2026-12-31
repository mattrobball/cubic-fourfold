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

-- The bundled product and scheme pullback disagree at implicit transparency in Category.assoc.
set_option backward.isDefEq.respectTransparency false in
/-- The Weil trace on a cartesian presentation of a product, in projection order. -/
theorem bigJFixed_weil_product_trace {X Y Z : (SmoothProjectiveScheme ℂ).FullSubcategory}
    {d e : ℕ} (hX : IsNonemptyEquidimensional X d) (hY : IsNonemptyEquidimensional Y e)
    (hZ : IsNonemptyEquidimensional Z (d + e)) (p : Z ⟶ X) (q : Z ⟶ Y)
    (h : IsPullback p.hom.left q.hom.left X.obj.hom Y.obj.hom) :
    let W := bettiWeil.toWeilData
    ∀ (a : W.H X) (b : W.H Y),
    W.traceProj Z (d + e) hZ (W.pull p a * W.pull q b) =
      W.traceProj X d hX a * W.traceProj Y e hY b := by
  intro W a b
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  let j : SmoothProjectiveScheme.prod X Y ⟶ Z :=
    ObjectProperty.homMk (Over.homMk (U := (SmoothProjectiveScheme.prod X Y).obj)
      (V := Z.obj) h.isoPullback.inv (by
        rw [← Over.w p.hom, ← Category.assoc, h.isoPullback_inv_fst]
        rfl))
  have : IsIso j.hom.left := inferInstanceAs (IsIso h.isoPullback.inv)
  have jp : j ≫ p = fst X Y := hom_ext_left h.isoPullback_inv_fst
  have jq : j ≫ q = snd X Y := hom_ext_left h.isoPullback_inv_snd
  rw [← traceProj_pull_of_isIso (W := W) (hA := T.poincareDuality) (hB := T.kunneth)
    (hC := T.cycleClassAxiom) j hZ (isNonemptyEquidimensional_prod hX hY),
    map_mul, pull_pull, pull_pull, jp, jq]
  exact traceProj_pull_fst_mul_pull_snd (W := W) T.kunneth.kunnethTrace hX hY _ a b

-- The complexification map lands in a direct sum, definitionally the ordinary cohomology ring.
-- At implicit transparency map_add and map_smul cannot recognize the pullbacks on that sum.
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the complex fundamental class is multiplicative on exterior products. -/
theorem bigJFixed_product_trace (X Y Z : SmoothProjectiveComplexVariety)
    (p : Z.over ⟶ X.over) (q : Z.over ⟶ Y.over)
    (h : IsPullback p.left q.left X.over.hom Y.over.hom)
    (a : CohomologyRing X) (b : CohomologyRing Y) :
    cohomologyForm Z (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a *
      ordinaryCohomologyPullback ℂ (complexAnalytification.map q).hom b) =
    cohomologyForm X a * cohomologyForm Y b := by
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
  have add : n Z = n X + n Y := by
    have : SmoothOfRelativeDimension (n X) q.left :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (n X)) h inferInstance
    have : SmoothOfRelativeDimension (n X + n Y) Z.over.hom := by
      rw [← Over.w q]
      infer_instance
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
  have prod (u : O X) (v : O Y) :
      tr Z (ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom u *
        ordinaryCohomologyPullback ℚ (complexAnalytification.map q).hom v) = tr X u * tr Y v := by
    let p' : obj Z ⟶ obj X := ObjectProperty.homMk p
    let q' : obj Z ⟶ obj Y := ObjectProperty.homMk q
    have hh := bigJFixed_weil_product_trace (dim X) (dim Y) (add ▸ dim Z : IsNonemptyEquidimensional (obj Z) (n X + n Y)) p' q' h u v
    rw [trrBetti_pull p', trrBetti_pull q'] at hh
    unfold tr
    have unify (m : ℕ) (hm : IsNonemptyEquidimensional (obj Z) m) (he : m = n X + n Y) :
        bettiWeil.toWeilData.traceProj (obj Z) m hm =
        bettiWeil.toWeilData.traceProj (obj Z) (n X + n Y) (add ▸ dim Z) := by
      subst m
      rfl
    rw [unify _ (dim Z) add]
    exact hh
  change cohomologyForm Z (pull p a * pull q b) = _
  have ha : a ∈ Submodule.span ℂ (Set.range (ι X)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan X]; trivial
  have hb : b ∈ Submodule.span ℂ (Set.range (ι Y)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan Y]; trivial
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add, add_mul, i, j]
  | smul c a _ i => simp only [map_smul, smul_mul_assoc, i]
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ i j => simp only [map_add, mul_add, i, j]
    | smul c b _ i => simp only [map_smul, mul_smul_comm, i]
    | mem _ h =>
      obtain ⟨v,rfl⟩ := h
      have hh := congrArg (fun t : ℚ => (t : ℂ)) (prod u v)
      rw [Rat.cast_mul, norm, norm, norm, add, pow_add, rationalToComplexMap_mul] at hh
      rw [hnat p, hnat q]
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n X) (show (c : ℂ) ≠ 0 by exact_mod_cast hc))
        (pow_ne_zero (n Y) (show (c : ℂ) ≠ 0 by exact_mod_cast hc)))
      exact hh.trans (mul_mul_mul_comm _ _ _ _)
end HodgeAtoms
