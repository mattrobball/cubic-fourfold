module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.trace_square
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public import Other.AlgebraicGeometry.ComplexPoint.Basic
public section

open CategoryTheory AlgebraicGeometry Stacks.WeilCohomology
open scoped DirectSum

namespace HodgeAtoms

open BettiWeil

set_option backward.isDefEq.respectTransparency false

/-- The Betti Weil pullback is the ordinary pullback on the direct sum. -/
@[blueprint "HodgeAtoms.trrBetti_pull"]
theorem trrBetti_pull {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (p : X ⟶ Y)
    (x : ⨁ n : ℕ, bettiNatPiece Y n) :
    bettiWeil.toWeilData.pull p x =
      ordinaryCohomologyPullback ℚ (complexAnalytification.map p.hom).hom x := by
  change bettiPull p x = ordinaryCohomologyPullback ℚ (bettiMap p).hom x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | of n a =>
    rw [bettiPull_of]
    symm
    refine (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ (bettiMap p))
      (DirectSum.of _ n a)).trans ?_
    exact DirectSum.lmap_of (fun i => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
      (k := ℚ) (M := ModuleCat.of ℚ ℚ) (bettiMap p) i).hom) n a

/-- Trace base change with rational fundamental class evaluations, independently
of the coordinate used to untwist the Weil cohomology theory. -/
@[blueprint "HodgeAtoms.trrBetti_square"]
theorem trrBetti_square {L Y Z R P : (SmoothProjectiveScheme ℂ).FullSubcategory}
    {d e f : ℕ} (hL : IsNonemptyEquidimensional L d) (hY : IsNonemptyEquidimensional Y e)
    (hZ : IsNonemptyEquidimensional Z f) (hR : IsNonemptyEquidimensional R (e + f))
    (hP : IsNonemptyEquidimensional P (d + f))
    [AlgebraicGeometry.IsIntegral L.obj.left] [SmoothOfRelativeDimension d L.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left] [SmoothOfRelativeDimension e Y.obj.hom]
    [AlgebraicGeometry.IsIntegral R.obj.left] [SmoothOfRelativeDimension (e + f) R.obj.hom]
    [AlgebraicGeometry.IsIntegral P.obj.left] [SmoothOfRelativeDimension (d + f) P.obj.hom]
    (a : L ⟶ Y) (b : R ⟶ Y) (t : R ⟶ Z) (l : P ⟶ L) (r : P ⟶ R)
    (hr : IsPullback b.hom.left t.hom.left Y.obj.hom Z.obj.hom)
    (hp : IsPullback l.hom.left r.hom.left a.hom.left b.hom.left) :
    let W := bettiWeil.toWeilData
    let tr := fun (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ)
      [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension n X.obj.hom]
      (x : ⨁ i : ℕ, bettiNatPiece X i) =>
        letI := bettiIsProjective X
        ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
          (M := ModuleCat.of ℚ ℚ) ℚ (2 * n) (x (2 * n))).hom (rationalFundamentalClass n X.obj)
    ∀ (u : W.H L) (v : W.H Y),
      (∀ y : W.H Y, tr Y e (v * y) =
        tr L d (u * W.pull a y)) →
      ∀ w : W.H R,
        tr P (d + f) (W.pull l u *
          W.pull r w) =
        tr R (e + f) (W.pull b v * w) := by
  intro W tr u v hu w
  obtain ⟨c, hc, htr⟩ := trrBetti_trace
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  have ht (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ)
      [AlgebraicGeometry.IsIntegral X.obj.left] [SmoothOfRelativeDimension n X.obj.hom]
      (hX : IsNonemptyEquidimensional X n) (x : W.H X) :
      W.traceProj X n hX x = c ^ n * tr X n x := by
    let : IsProjective X.obj.hom := bettiIsProjective X
    exact htr X n hX x
  have hv (y : W.H Y) :
      W.traceProj Y e hY ((c ^ d • (v : W.H Y)) * y) =
        W.traceProj L d hL ((c ^ e • (u : W.H L)) * W.pull a y) := by
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, ht, ht, smul_eq_mul, smul_eq_mul,
      hu]
    exact mul_left_comm _ _ _
  have he := trrTrace_square (W := W) T.poincareDuality T.kunneth T.cycleClassAxiom
    hL hY hZ hR hP a b t l r hr hp (c ^ e • u) (c ^ d • v) hv w
  rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
    ht, ht, smul_eq_mul, smul_eq_mul, pow_add, pow_add, mul_assoc (c ^ d) (c ^ f), mul_assoc (c ^ e) (c ^ f),
    mul_left_comm (c ^ e) (c ^ d)] at he
  exact mul_left_cancel₀ (pow_ne_zero f hc) (mul_left_cancel₀ (pow_ne_zero e hc)
    (mul_left_cancel₀ (pow_ne_zero d hc) he))

end HodgeAtoms
