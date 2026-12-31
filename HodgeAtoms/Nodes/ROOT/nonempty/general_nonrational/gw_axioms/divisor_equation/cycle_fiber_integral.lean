module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.proper_dm_stack_chow_smooth_projective_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sigma.Interval

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- Fibre integration of a divisor class along the forgetful map, for an arbitrary rational Chow
class `a` on `M_{0,n}(Y, β)`: pairing `D ⊠ α` with the evaluation class of the flat pullback of
`a` to `M_{0,n+1}(Y, β)` gives `(D · β)` times the pairing of `α` with the evaluation class
of `a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral"]
theorem firstMarkingCycleFiberIntegral
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (hβ : β ≠ 0) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let TP : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over n))
    let TP' : TopCat.{0} := TopCat.of (ComplexPoint (schemePower Y.over (n + 1)))
    let drop : TP' ⟶ TP := complexAnalytification.map (schemePowerDropFirst Y.over n)
    let βℂ : Homology ℂ TY 2 :=
      HodgeAtoms.integralToComplexHomology (ComplexPoint Y.over) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison TY 2 β)
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (d : ℕ) (a : rationalChowGroup M.X (d : ℤ))
      (D : TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (α : TP.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d)),
      mixedKroneckerPairing ℂ TP' (2 * (d + 1))
          ((ordinaryCohomologyPullback ℂ (schemePowerProjTop Y.over (n + 1) 0).hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TY.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) *
            ordinaryCohomologyPullback ℂ drop.hom
              (DirectSum.lof ℂ ℕ
                (fun r => ↥(TP.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
                (2 * d) α)) (2 * (d + 1)))
          (evaluationCycleClass Y (n + 1) β (d + 1)
            (rationalChowFlatPullback hM' hM g flat 1 pure (d : ℤ) a)) =
        (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ *
          mixedKroneckerPairing ℂ TP (2 * d) α (evaluationCycleClass Y n β d a) := by
  intro M M' g TY TP TP' drop βℂ hM hM' flat pure d a D α
  have hMprop : dmFiniteTypeProperStacks.IsProperStack M :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  refine Exists.elim (properDMStackChow_smoothProjective_generators M hM hMprop d a) fun m h1 => ?_
  refine Exists.elim h1 fun c h2 => ?_
  refine Exists.elim h2 fun T h3 => ?_
  refine Exists.elim h3 fun hInt h4 => ?_
  refine Exists.elim h4 fun hNoeth h5 => ?_
  refine Exists.elim h5 fun hProj h6 => ?_
  refine Exists.elim h6 fun hSmooth h7 => ?_
  refine Exists.elim h7 fun f h8 => ?_
  refine Exists.elim h8 fun t h9 => ?_
  have ht := h9.1
  have ha := h9.2
  have hLTensorSmul : ∀ {A : Type 1} {B : Type 0} [AddCommGroup A] [AddCommGroup B]
      (l : A →ₗ[ℤ] B) (q : ℚ) (x : ℚ ⊗[ℤ] A),
      LinearMap.lTensor ℚ l (q • x) = q • LinearMap.lTensor ℚ l x := by
    intro A B _ _ l q x
    induction x using TensorProduct.inductionOn with
    | tmul r b => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  let evalLin (k r : ℕ) :
      rationalChowGroup (stableMapDMRealization Y k β).X (r : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint (schemePower Y.over k))) (2 * r) :=
    { toFun := evaluationCycleClass Y k β r
      map_add' := fun x y => by
        dsimp only [evaluationCycleClass]
        rw [map_add, map_add, map_add]
      map_smul' := fun q x => by
        dsimp only [evaluationCycleClass]
        rw [map_smul]
        erw [hLTensorSmul]
        rw [map_smul]
        rfl }
  let term : Fin m → rationalChowGroup M.X (d : ℤ) := fun i =>
    letI : IsProjective (T i).hom := hProj i
    chowProperPushforward ℂ (d : ℤ)
      (schemeStackOver_dm_ft (T i)) hM (f i)
      (properDMStack_hom_isProper (schemeStackOver_dm_ft (T i)) hM
        (schemeStackOver_isProper (T i)) (f i))
      (t i)
  change mixedKroneckerPairing ℂ TP' (2 * (d + 1)) _
      (evalLin (n + 1) (d + 1) (rationalChowFlatPullback hM' hM g flat 1 pure (d : ℤ) a)) =
    (TY.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ *
      mixedKroneckerPairing ℂ TP (2 * d) α (evalLin n d a)
  have ha' : a = ∑ i : Fin m, c i • term i := ha
  rw [ha', map_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : AlgebraicGeometry.IsIntegral (T i).left := hInt i
  have : IsLocallyNoetherian (T i).left := hNoeth i
  have : IsProjective (T i).hom := hProj i
  have : SmoothOfRelativeDimension d (T i).hom := hSmooth i
  rw [map_smul, map_smul, map_smul, map_smul, map_smul,
    Algebra.smul_def, Algebra.smul_def, mul_left_comm]
  congr 1
  refine Exists.elim (stabilizationPullback_evaluationCycle Y n β hβ hM hM' flat pure d (T i)
    (f i) (t i)) fun ξ hs1 => ?_
  refine Exists.elim hs1 fun e hs2 => ?_
  refine Exists.elim hs2 fun φ hs3 => ?_
  have hφ₁ := hs3.1
  have hφ₂ := hs3.2.1
  have hEvalN := hs3.2.2.1
  have hEvalN1 := hs3.2.2.2
  have hYn := schemePower_projective_integral Y n
  have hYn1 := schemePower_projective_integral Y (n + 1)
  have : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYn.1
  have : IsLocallyNoetherian (schemePower Y.over n).left := hYn.2.1
  have : IsProjective (schemePower Y.over n).hom := hYn.2.2.1
  have : AlgebraicGeometry.IsIntegral (schemePower Y.over (n + 1)).left := hYn1.1
  have : IsLocallyNoetherian (schemePower Y.over (n + 1)).left := hYn1.2.1
  have : IsProjective (schemePower Y.over (n + 1)).hom := hYn1.2.2.1
  let pr0 : schemePower Y.over (n + 1) ⟶ Y.over := Over.homMk
    (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0)
    (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) 0)
  have hKey := nodalCurveFamily_fiberIntegral Y.over (schemePower Y.over n)
    (schemePower Y.over (n + 1)) pr0 (schemePowerDropFirst Y.over n) n d β (T i)
    ξ.toStableMap.obj ξ.fiber_class e φ hφ₁ hφ₂ D α
  have hti := ht i
  dsimp only [evalLin, LinearMap.coe_mk, AddHom.coe_mk, term]
  rw [hEvalN1, hEvalN, hti]
  exact hKey

end HodgeAtoms.Stack
