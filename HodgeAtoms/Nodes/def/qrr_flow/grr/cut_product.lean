module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_space
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothIntersectionProduct
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.DimensionDropApplications
import Mathlib.LinearAlgebra.TensorProduct.Lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import Mathlib.Data.Finset.Sort
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.power_head
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_intersection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_matched
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.tensor_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.node_functionals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.over_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration_eq_mixed_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Join two evaluation cycles at the last and first coordinates, then
discard the common coordinate and restore the order of the markings. -/
def qrrFlowGRRCutProduct (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s)) (i j : ℤ) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card + 1)).left i) →ₗ[ℚ]
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card + 2)).left j) →ₗ[ℚ]
    TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (s + 1)).left
      (i + j - (TopologicalSpace.dim Y.over.left : ℤ))) := by
  letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
    fun n => (schemePower_projective_integral Y n).2.1
  letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.1
  letI : ∀ n, LocallyOfFiniteType (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.2.1
  let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let Z := schemePower Y.over (s + 1)
  let a := π _ (Fin.last (I.card))
  let b := π (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
  let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
  have ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  have : IsProper a.left := IsProper.of_comp a.left Y.over.hom
  have : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  have hW : IsProper W.hom := by
    change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    infer_instance
  have : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; exact hW
  have : IsProper q.left := IsProper.of_comp q.left Z.hom
  let C := Stacks.Chow.fieldChowSituation ℂ
  let n := TopologicalSpace.dim Y.over.left
  let d := i + j - (n : ℤ)
  have hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
  let B := Stacks.Chow.smoothIntersectionProductBilin C
    (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
    Y.over.hom hd a.left b.left i j
  let push := Stacks.Chow.properChowPushforward C W.hom Z.hom q.left (Over.w q) d
    (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence C W.hom Z.hom q.left (Over.w q) d)
  let e₁ := (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i).toIntLinearEquiv.toLinearMap
  let e₂ := (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j).toIntLinearEquiv.toLinearMap
  let e₃ := (tauCeti_chowEquiv Z.hom d).symm.toIntLinearEquiv.toLinearMap
  let K := (((B.comp e₁).compl₂ e₂).compr₂ (e₃.comp push.toIntLinearMap))
  exact LinearMap.liftBaseChange ℚ ((LinearMap.baseChangeHom ℤ ℚ _ _).comp K)

/-- On pure tensors the cut operation multiplies coefficients and pushes
forward the integral smooth intersection product over the common label. -/
theorem qrrFlowGRRCutProduct_tmul (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s))
    (i j : ℤ) (u v : ℚ) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
    let L := schemePower Y.over (I.card + 1)
    let R := schemePower Y.over (Iᶜ.card + 2)
    let Z := schemePower Y.over (s + 1)
    let a := π _ (Fin.last (I.card))
    let b := π (Iᶜ.card + 2) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let tail (t : Fin s) : W ⟶ Y.over :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
    let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
    letI ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI : IsProper a.left := IsProper.of_comp a.left Y.over.hom
    letI : IsProper b.left := IsProper.of_comp b.left Y.over.hom
    letI hW : IsProper W.hom := by
      change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
      infer_instance
    letI : IsProper (q.left ≫ Z.hom) := by rw [Over.w]; exact hW
    letI : IsProper q.left := IsProper.of_comp q.left Z.hom
    let C := Stacks.Chow.fieldChowSituation ℂ
    let n := TopologicalSpace.dim Y.over.left
    let d := i + j - (n : ℤ)
    letI hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
    let B := Stacks.Chow.smoothIntersectionProductBilin C
      (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
      Y.over.hom hd a.left b.left i j
    let push := Stacks.Chow.properChowPushforward C W.hom Z.hom q.left (Over.w q) d
      (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence C W.hom Z.hom q.left (Over.w q) d)
    let e₁ := (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i).toIntLinearEquiv.toLinearMap
    let e₂ := (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j).toIntLinearEquiv.toLinearMap
    let e₃ := (tauCeti_chowEquiv Z.hom d).symm.toIntLinearEquiv.toLinearMap
    ∀ (x : ChowGroup L.left i) (y : ChowGroup R.left j),
      qrrFlowGRRCutProduct Y I i j (u ⊗ₜ[ℤ] x) (v ⊗ₜ[ℤ] y) =
        (u * v) ⊗ₜ[ℤ] e₃ (push (B (e₁ x) (e₂ y))) := by
  dsimp only [qrrFlowGRRCutProduct]
  intro x y
  rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_tmul]
  rfl

/-- The map out of the matched pair has the prescribed analytic coordinates
on both ordered branches after forgetting the common node. -/
theorem qrrFlowGRRCutCoordinates (Y P : Over (Spec (.of ℂ))) {s : ℕ} (I : Finset (Fin s))
    (l : P ⟶ schemePower Y (I.card + 1)) (r : P ⟶ schemePower Y (Iᶜ.card + 2)) :
    let π (n : ℕ) (i : Fin n) : schemePower Y n ⟶ Y :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i)
    let tail (t : Fin s) : P ⟶ Y :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
    let q := schemePowerLift Y _ (Fin.snoc (α := fun _ => P ⟶ Y) tail (r ≫ π _ (Fin.last _)))
    let f := Stack.schemePowerProjTop Y (s + 1)
    let g := Stack.schemePowerProjTop Y (I.card + 1)
    let h := Stack.schemePowerProjTop Y (Iᶜ.card + 2)
    let M := complexAnalytification
    M.map q ≫ f (Fin.last s) = M.map r ≫ h (Fin.last _) ∧
      (∀ t, M.map q ≫ f (I.orderEmbOfFin rfl t).castSucc = M.map l ≫ g t.castSucc) ∧
      (∀ t, M.map q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc = M.map r ≫ h t.castSucc.succ) := by
  intro π tail q f g h M
  let labels : Fin (s+1) → (P ⟶ Y) :=
    Fin.snoc (α := fun _ => P ⟶ Y) tail (r ≫ π _ (Fin.last _))
  have he (i : Fin (s + 1)) : M.map q ≫ f i = M.map (labels i) :=
    (M.map_comp q (π _ i)).symm.trans (congrArg M.map (schemePowerLift_proj Y _ labels i))
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    simp only [labels, Fin.snoc_last]
    exact M.map_comp _ _
  · intro t
    rw [he]
    simp only [labels, Fin.snoc_castSucc]
    let u := I.orderIsoOfFin rfl t
    change M.map (tail u.val) = _
    rw [show tail u.val = l ≫ π _ t.castSucc from by
      unfold tail
      rw [dite_eq_left u.property]
      change l ≫ π _ (((I.orderIsoOfFin rfl).symm u).castSucc) = _
      rw [show (I.orderIsoOfFin rfl).symm u = t from (I.orderIsoOfFin rfl).symm_apply_apply t]]
    exact M.map_comp _ _
  · intro t
    rw [he]
    simp only [labels, Fin.snoc_castSucc]
    let u := Iᶜ.orderIsoOfFin rfl t
    change M.map (tail u.val) = _
    rw [show tail u.val = r ≫ π _ t.castSucc.succ from by
      unfold tail
      rw [dite_eq_right (Finset.mem_compl.mp u.property)]
      change r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm u).castSucc.succ) = _
      rw [show (Iᶜ.orderIsoOfFin rfl).symm u = t from (Iᶜ.orderIsoOfFin rfl).symm_apply_apply t]]
    exact M.map_comp _ _

/-- Matching cycles over the shared label gives the intersection of their
pullbacks on the matched power, in codimension grading. -/
theorem qrrFlowGRRCutInteger (Y : SmoothProjectiveComplexVariety) {s : ℕ} (I : Finset (Fin s))
    (i j : ℤ) :
    letI : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
    letI : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
    letI : ∀ n, LocallyOfFiniteType (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
    let π (n : ℕ) (r : Fin n) : schemePower Y.over n ⟶ Y.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) r)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) r)
    let L := schemePower Y.over (I.card + 1)
    let R := schemePower Y.over (Iᶜ.card + 2)
    let a := π _ (Fin.last (I.card))
    let b := π (Iᶜ.card + 2) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    letI ha : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI hb : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
    letI : IsProper a.left := IsProper.of_comp a.left Y.over.hom
    letI : IsProper b.left := IsProper.of_comp b.left Y.over.hom
    letI hW : IsProper W.hom := by
      change IsProper (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
      infer_instance
    letI : IsProper l.left := by
      change IsProper (pullback.fst a.left b.left)
      infer_instance
    letI : IsProper r.left := by
      change IsProper (pullback.snd a.left b.left)
      infer_instance
    let C := Stacks.Chow.fieldChowSituation ℂ
    let n := TopologicalSpace.dim Y.over.left
    let d := i + j - (n : ℤ)
    letI hd := Stacks.AlgebraicGeometry.relativeDimension_of_smoothOfRelativeDimension Y.over.hom n
    let B := Stacks.Chow.smoothIntersectionProductBilin C
      (fun x _ => Stacks.Chow.fieldChowSituation_dimensionFunction ℂ x)
      Y.over.hom hd a.left b.left i j
    let D := (I.card + 1) * n
    let E := (Iᶜ.card + 1) * n
    let c := (D : ℤ) - i
    let e := ((n + E : ℕ) : ℤ) - j
    ∀ [Smooth L.hom] [Smooth R.hom] [Smooth W.hom]
      (x : ChowGroup L.left i) (y : ChowGroup R.left j),
    chowGroupToCodimension W.hom d (c + e)
        (B (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i x)
          (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j y)) =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c e
        (Stacks.Chow.codimensionGysin W.hom L.hom (Over.w l) c
          (chowGroupToCodimension L.hom i c (tauCeti_chowEquiv L.hom i x)))
        (Stacks.Chow.codimensionGysin W.hom R.hom (Over.w r) e
          (chowGroupToCodimension R.hom j e (tauCeti_chowEquiv R.hom j y))) := by
  intro π L R a b W l r C n d B D E c e hL hR hW x y
  let N := n
  let : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
      fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
      fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      fun n => (schemePower_projective_integral Y n).2.2.2.1
  let U := schemePower Y.over (Iᶜ.card + 1)
  let t : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 1)
  have hr : IsPullback b.left t.left Y.over.hom U.hom :=
    trrPower_head_pullback Y.over (Iᶜ.card + 1)
  have hp : IsPullback l.left r.left a.left b.left := IsPullback.of_hasPullback _ _
  have hw := hp.paste_vert hr
  rw [Over.w a] at hw
  let : SmoothOfRelativeDimension D L.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension E U.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension (N + E) R.hom := by
    rw [show N + E = (Iᶜ.card + 2) * N by unfold E N; ring]
    exact schemePower_smoothOfRelativeDimension Y.over N _
  obtain ⟨hWi, hWs, hWp⟩ := trrCutProduct_space D E l (r ≫ t) hw
  let : IsProper (a.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper (b.left ≫ Y.over.hom) := by rw [Over.w]; infer_instance
  let : IsProper a.left := IsProper.of_comp a.left Y.over.hom
  let : IsProper b.left := IsProper.of_comp b.left Y.over.hom
  let : Smooth (a.left ≫ Y.over.hom) := by rw [Over.w]; exact hL
  let : Smooth (b.left ≫ Y.over.hom) := by rw [Over.w]; exact hR
  let : Smooth (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom)) := hW
  let : IsProper l.left := inferInstanceAs (IsProper (pullback.fst a.left b.left))
  let : IsProper r.left := inferInstanceAs (IsProper (pullback.snd a.left b.left))
  have da := relativeDimension_congr (Over.w a).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension D L.hom)
  have db := relativeDimension_congr (Over.w b).symm
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (N + E) R.hom)
  have dm := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension (D + E) W.hom
  have hz := trrChow_intersection Y.over.hom
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension N Y.over.hom)
    a.left b.left da db dm (by omega) i j c e (by unfold c; omega) (by unfold e; omega)
    (tauCeti_chowEquiv (a.left ≫ Y.over.hom) i x) (tauCeti_chowEquiv (b.left ≫ Y.over.hom) j y)
  have changeBase {S : Scheme} [IsLocallyNoetherian S]
      {p q : S ⟶ (Stacks.Chow.fieldChowSituation ℂ).S} [Smooth p] [Smooth q] (h : p = q)
      (k m : ℤ) (v : ChowGroup S k) :
      HEq (chowGroupToCodimension p k m (tauCeti_chowEquiv p k v))
        (chowGroupToCodimension q k m (tauCeti_chowEquiv q k v)) := by
    subst q
    rfl
  refine hz.trans ?_
  exact congrArg₂ (fun v w => Stacks.Chow.codimensionIntersectionProduct ℂ W.hom c e v w)
    (trrChow_gysin_congr (Over.w a) rfl _ (Over.w l) (changeBase (Over.w a) i c x))
    (trrChow_gysin_congr (Over.w b) rfl _ (Over.w r) (changeBase (Over.w b) j e y))

/-- Realization of the cut cycle by the product of the two Poincaré duals
on the matched space, paired against pullbacks from the remaining labels. -/
theorem qrrFlowGRRCutRealization (Y : SmoothProjectiveComplexVariety)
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
    let L := schemePower Y.over (I.card + 1)
    let R := schemePower Y.over (Iᶜ.card + 2)
    let Z := schemePower Y.over (s + 1)
    let a := π _ (Fin.last (I.card))
    let b := π (Iᶜ.card + 2) 0
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
      (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
    let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
      (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
    let tail (t : Fin s) : W ⟶ Y.over :=
      if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
      else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
    let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
    let U := schemePower Y.over (Iᶜ.card + 1)
    let t : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 1)
    let D := (I.card + 1) * N
    let E := (Iᶜ.card + 1) * N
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
      ∀ C : O Z, ev _ _ (qrrFlowGRRCutProduct Y I i j x y) C =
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
  let e := (totalMixedKroneckerPairing ℚ (P (s + 1)) C).comp (projectiveCycleClassTotal Z k)
  refine trrTensor_pair (qrrFlowGRRCutProduct Y I i j) e ((pull l).toLinearMap.comp f)
    ((pull r).toLinearMap.comp g) T (pull q C) ?_ x y
  intro u v
  rw [qrrFlowGRRCutProduct_tmul Y I i j 1 1, one_mul]
  let l' : obj W ⟶ obj L := ObjectProperty.homMk l
  let r' : obj W ⟶ obj R := ObjectProperty.homMk r
  have hm := trrBetti_matched (D + E) l' r' c d i j k
    (by unfold c d k; omega) u v _ (qrrFlowGRRCutInteger Y I i j u v) (pull q C)
  exact (trrBetti_push_stacks W Z q k _ C).trans hm

/-- Integration of the right cycle against a fixed insertion, along the first
coordinate, gives the class to insert at the last coordinate of the left cycle. -/
theorem qrrFlowGRRCutTransfer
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
    let f := Stack.schemePowerProjTop Y.over (s + 1)
    let g := Stack.schemePowerProjTop Y.over (I.card + 1)
    let h := Stack.schemePowerProjTop Y.over (Iᶜ.card + 2)
    ∀ (y : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (Iᶜ.card + 2)).left j))
      (B : OrdinaryCohomologyRing (P (Iᶜ.card + 2)) ℚ),
    ∃ u : ⨁ r, H r,
      (∀ v : ⨁ r, H r, integral (v * u) =
        ev _ j y (ordinaryCohomologyPullback ℚ (h 0).hom v * B)) ∧
      ∀ (x : TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over (I.card + 1)).left i))
        (A : OrdinaryCohomologyRing (P (I.card + 1)) ℚ)
        (C : OrdinaryCohomologyRing (P (s + 1)) ℚ),
      (∀ (W : TopCat.{0}) (l : W ⟶ P (I.card + 1)) (r : W ⟶ P (Iᶜ.card + 2))
          (q : W ⟶ P (s + 1)),
        q ≫ f (Fin.last s) = r ≫ h (Fin.last _) →
        (∀ t, q ≫ f (I.orderEmbOfFin rfl t).castSucc = l ≫ g t.castSucc) →
        (∀ t, q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc = r ≫ h t.castSucc.succ) →
        ordinaryCohomologyPullback ℚ q.hom C =
          ordinaryCohomologyPullback ℚ l.hom A * ordinaryCohomologyPullback ℚ r.hom B) →
      ev _ _ (qrrFlowGRRCutProduct Y I i j x y) C =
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
  let L := schemePower Y.over (I.card + 1)
  let R := schemePower Y.over (Iᶜ.card + 2)
  let Z := schemePower Y.over (s + 1)
  let a := π _ (Fin.last (I.card))
  let b := π (Iᶜ.card + 2) 0
  let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
  let l : W ⟶ L := Over.homMk (pullback.fst a.left b.left)
    (by change _ ≫ L.hom = _ ≫ a.left ≫ _; rw [Over.w])
  let r : W ⟶ R := Over.homMk (pullback.snd a.left b.left)
    (by change _ ≫ R.hom = _ ≫ a.left ≫ _; rw [← Category.assoc, pullback.condition, Category.assoc, Over.w])
  let tail (t : Fin s) : W ⟶ Y.over :=
    if h : t ∈ I then l ≫ π _ (((I.orderIsoOfFin rfl).symm ⟨t, h⟩).castSucc)
    else r ≫ π _ (((Iᶜ.orderIsoOfFin rfl).symm ⟨t, Finset.mem_compl.mpr h⟩).castSucc.succ)
  let q : W ⟶ Z := schemePowerLift Y.over _ (Fin.snoc (α := fun _ => W ⟶ Y.over) tail (r ≫ π _ (Fin.last _)))
  let U := schemePower Y.over (Iᶜ.card + 1)
  let t : R ⟶ U := schemePowerDropFirst Y.over (Iᶜ.card + 1)
  let D := (I.card + 1) * N
  let E := (Iᶜ.card + 1) * N
  let O := fun X => OrdinaryCohomologyRing (ComplexPoint X) ℚ
  let tr := fun (X : Over (Spec (.of ℂ))) (n : ℕ)
      [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension n X.hom]
      [IsProjective X.hom] (x : O X) =>
    ((TopCat.of (ComplexPoint X)).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * n) (x (2 * n))).hom (rationalFundamentalClass n X)
  let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
    show O X' →ₐ[ℚ] O X from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
  have hr : IsPullback b.left t.left Y.over.hom U.hom :=
    trrPower_head_pullback Y.over (Iᶜ.card + 1)
  have hp : IsPullback l.left r.left a.left b.left := IsPullback.of_hasPullback _ _
  have hw := hp.paste_vert hr
  rw [Over.w a] at hw
  let : SmoothOfRelativeDimension D L.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension E U.hom := schemePower_smoothOfRelativeDimension Y.over N _
  let : SmoothOfRelativeDimension (N + E) R.hom := by
    rw [show N + E = (Iᶜ.card + 2) * N by unfold E; ring]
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
  obtain ⟨ξ, η, hx, hy, hxy⟩ := qrrFlowGRRCutRealization Y s I i j x y
  obtain ⟨h0, hI, hJ⟩ := qrrFlowGRRCutCoordinates Y.over W I l r
  have hq : pull q C = pull l A * pull r B :=
    hc (TopCat.of (ComplexPoint W)) (complexAnalytification.map l)
      (complexAnalytification.map r) (complexAnalytification.map q) h0 hI hJ
  have hv (z : O Y.over) :
      tr Y.over N (left F * z) = tr L D ((ξ * A) * pull a z) := by
    rw [← htr, mul_assoc]
    exact (hleft F z).trans (hx (A * pull a z))
  have he : tr W (D + E) (pull l (ξ * A) * pull r (B * η)) =
      tr R (N + E) (pull b (left F) * (B * η)) :=
    trrBetti_over_square D N E a b t l r hr hp (ξ * A) (left F) hv (B * η)
  change ev _ _ (qrrFlowGRRCutProduct Y I i j x y) C = F (right G)
  rw [hxy, hq, ← hleft F, hright G]
  change _ = ev _ j y (pull b (left F) * B)
  rw [hy]
  simpa only [map_mul, mul_assoc] using he

end HodgeAtoms
