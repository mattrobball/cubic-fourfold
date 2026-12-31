module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.node_functionals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.over_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.power_head
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- Integration of the right cycle against a fixed insertion, along the first
coordinate, gives the class to insert at the last coordinate of the left cycle. -/
@[blueprint "HodgeAtoms.trrCutProduct_transfer"]
theorem trrCutProduct_transfer
    (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (i j : ℤ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    letI : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let P := fun n => TopCat.of (ComplexPoint (schemePower Y.over n))
    let ev := fun (n : ℕ) (k : ℤ)
        (z : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k)) =>
      (totalMixedKroneckerPairing ℚ (P n)).flip
        (projectiveCycleClassTotal (schemePower Y.over n) k z)
    let f := Stack.schemePowerProjTop Y.over (s + 3)
    let g := Stack.schemePowerProjTop Y.over (I.card + 2)
    let h := Stack.schemePowerProjTop Y.over (Iᶜ.card + 3)
    ∀ (y : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card + 3)).left j))
      (B : OrdinaryCohomologyRing (P (Iᶜ.card + 3)) ℚ),
    ∃ u : ⨁ r, H r,
      (∀ v : ⨁ r, H r, integral (v * u) =
        ev _ j y (ordinaryCohomologyPullback ℚ (h 0).hom v * B)) ∧
      ∀ (x : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card + 2)).left i))
        (A : OrdinaryCohomologyRing (P (I.card + 2)) ℚ)
        (C : OrdinaryCohomologyRing (P (s + 3)) ℚ),
      (∀ (W : TopCat.{0}) (l : W ⟶ P (I.card + 2)) (r : W ⟶ P (Iᶜ.card + 3))
          (q : W ⟶ P (s + 3)),
        q ≫ f 0 = l ≫ g 0 → q ≫ f 1 = r ≫ h 1 → q ≫ f 2 = r ≫ h 2 →
        (∀ t, q ≫ f (I.orderEmbOfFin rfl t).succ.succ.succ = l ≫ g t.succ.castSucc) →
        (∀ t, q ≫ f (Iᶜ.orderEmbOfFin rfl t).succ.succ.succ = r ≫ h t.succ.succ.succ) →
        ordinaryCohomologyPullback ℚ q.hom C =
          ordinaryCohomologyPullback ℚ l.hom A * ordinaryCohomologyPullback ℚ r.hom B) →
      ev _ _ (trrCutProduct Y I i j x y) C =
        ev _ i x (A * ordinaryCohomologyPullback ℚ (g (Fin.last _)).hom u) := by
  intro TY H N eQ integral P ev f g h y B
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 2)
  let R := schemePower Y.over (Iᶜ.card + 3)
  let Z := schemePower Y.over (s + 3)
  let a := π _ (Fin.last (I.card + 1))
  let b := π (Iᶜ.card + 3) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).succ.castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).succ.succ.succ)
  let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.cons (l ≫ π _ 0)
    (Fin.cons (r ≫ π _ 1) (Fin.cons (r ≫ π _ 2) tail)))
  let U := schemePower Y.over (Iᶜ.card + 2)
  let t : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 2)
  let D := (I.card + 2) * N
  let E := (Iᶜ.card + 2) * N
  let O := fun X => OrdinaryCohomologyRing (ComplexPoint X) ℚ
  let tr := fun (X : Over (Spec (.of ℂ))) (n : ℕ)
      [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension n X.hom]
      [IsProjective X.hom] (x : O X) =>
    ((TopCat.of (ComplexPoint X)).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * n) (x (2 * n))).hom (rationalFundamentalClass n X)
  let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
    show O X' →ₐ[ℚ] O X from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
  have hr : IsPullback b.left t.left Y.over.hom U.hom :=
    trrPower_head_pullback Y.over (Iᶜ.card + 2)
  have hp : IsPullback l.left r.left a.left b.left := IsPullback.of_hasPullback _ _
  have hw := hp.paste_vert hr
  rw [Over.w a] at hw
  let : SmoothOfRelativeDimension D L.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension E U.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension (N + E) R.hom := by
    rw [show N + E = (Iᶜ.card + 3) * N by unfold E; ring]
    exact schemePower_smoothOfRelativeDimension Y.over N _
  obtain ⟨hWi, hWs, hWp⟩ := trrCutProduct_space D E l (r ≫ t) hw
  have htr (z : O Y.over) : integral z = tr Y.over N z := by
    exact (rationalIntegration_eq_mixedKroneckerPairing Y N z).trans
      (mixedKroneckerPairing_rat_apply _ _ _ _)
  obtain ⟨left, right, hleft, hright⟩ := trrNode_functionals Y
  let G : Module.Dual ℚ (O Y.over) :=
    (ev _ j y).comp ((LinearMap.mulRight ℚ B).comp (pull b).toLinearMap)
  refine ⟨right G, hright G, ?_⟩
  intro x A C hc
  let F : Module.Dual ℚ (O Y.over) :=
    (ev _ i x).comp ((LinearMap.mulLeft ℚ A).comp (pull a).toLinearMap)
  obtain ⟨ξ, η, hx, hy, hxy⟩ := trrCutProduct_realization Y s I i j x y
  obtain ⟨h0, h1, h2, hI, hJ⟩ := trrCutProduct_coordinates Y.over W I l r
  have hq : pull q C = pull l A * pull r B :=
    hc (TopCat.of (ComplexPoint W)) (complexAnalytification.map l)
      (complexAnalytification.map r) (complexAnalytification.map q) h0 h1 h2 hI hJ
  have hv (z : O Y.over) :
      tr Y.over N (left F * z) = tr L D ((ξ * A) * pull a z) := by
    rw [← htr, mul_assoc]
    exact (hleft F z).trans (hx (A * pull a z))
  have he : tr W (D + E) (pull l (ξ * A) * pull r (B * η)) =
      tr R (N + E) (pull b (left F) * (B * η)) :=
    trrBetti_over_square D N E a b t l r hr hp (ξ * A) (left F) hv (B * η)
  change ev _ _ (trrCutProduct Y I i j x y) C = F (right G)
  rw [hxy, hq, ← hleft F, hright G]
  change _ = ev _ j y (pull b (left F) * B)
  rw [hy]
  simpa only [map_mul, mul_assoc] using he

end HodgeAtoms
