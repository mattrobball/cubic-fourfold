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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_matched
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_matched
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.tensor_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_product.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum TensorProduct
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false

/-- Realization of the cut cycle by the product of the two Poincaré duals
on the matched space, paired against pullbacks from the remaining labels. -/
@[blueprint "HodgeAtoms.trrCutProduct_realization"]
theorem trrCutProduct_realization (Y : SmoothProjectiveComplexVariety)
    (s : ℕ) (I : Finset (Fin s)) (i j : ℤ) :
    let N := TopologicalSpace.dim Y.over.left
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
    ∀ [SmoothOfRelativeDimension D L.hom] [SmoothOfRelativeDimension (N + E) R.hom]
      [AlgebraicGeometry.IsIntegral W.left] [SmoothOfRelativeDimension (D + E) W.hom]
      [IsProjective W.hom]
      (x : TensorProduct ℤ ℚ (ChowGroup L.left i)) (y : TensorProduct ℤ ℚ (ChowGroup R.left j)),
    ∃ (ξ : O L) (η : O R),
      (∀ A : O L, ev _ i x A = tr L D (ξ * A)) ∧
      (∀ B : O R, ev _ j y B = tr R (N + E) (B * η)) ∧
      ∀ C : O Z, ev _ _ (trrCutProduct Y I i j x y) C =
        tr W (D + E) (pull l ξ * pull q C * pull r η) := by
  intro N P ev π L R Z a b W l r tail q U _t D E O tr pull hL hR hWi hWs hWp x y
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let : Smooth L.hom := SmoothOfRelativeDimension.smooth D _
  let : Smooth R.hom := SmoothOfRelativeDimension.smooth (N + E) _
  let : Smooth W.hom := SmoothOfRelativeDimension.smooth (D + E) _
  let : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  let : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType W.hom)
  let : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  let : IsProper q.left := IsProper.of_comp q.left Z.hom
  let obj (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsProjective X.hom] :
      (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨X, inferInstanceAs (Smooth X.hom), stacksIsProjective_of_isProjective X.hom⟩
  let c := (D : ℤ) - i
  let d := ((N + E : ℕ) : ℤ) - j
  let k := i + j - (N : ℤ)
  let f := trrBetti_linear (obj L) c i
  let g := trrBetti_linear (obj R) d j
  refine ⟨f x, g y, ?_, ?_, ?_⟩
  · intro A
    exact trrBetti_linear_pair (obj L) D c i (sub_add_cancel _ _) x A
  · intro B
    have he := trrBetti_linear_pair (obj R) (N + E) d j (sub_add_cancel _ _) y B
    rw [trrBetti_linear_comm] at he
    exact he
  intro C
  let T : O W →ₗ[ℚ] ℚ :=
    { toFun := tr W (D + E)
      map_add' := by
        intro u v
        dsimp only [tr]
        rw [DirectSum.add_apply, map_add]
        rfl
      map_smul' := by
        intro a u
        dsimp only [tr]
        rw [DirectSum.smul_apply, map_smul]
        rfl }
  let e := (totalMixedKroneckerPairing ℚ (P (s + 3)) C).comp (projectiveCycleClassTotal Z k)
  refine trrTensor_pair (trrCutProduct Y I i j) e ((pull l).toLinearMap.comp f)
    ((pull r).toLinearMap.comp g) T (pull q C) ?_ x y
  intro u v
  rw [trrCutProduct_tmul Y I i j 1 1, one_mul]
  let l' : obj W ⟶ obj L := ObjectProperty.homMk l
  let r' : obj W ⟶ obj R := ObjectProperty.homMk r
  have hm := trrBetti_matched (D + E) l' r' c d i j k
    (by unfold c d k; omega) u v _ (trrChow_matched Y I i j u v) (pull q C)
  exact (trrBetti_push_stacks W Z q k _ C).trans hm

end HodgeAtoms
