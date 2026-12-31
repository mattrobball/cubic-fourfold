module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes

import TauCeti.Geometry.Manifold.Instances.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelRestrictionSupport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_mul
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.structural_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_native_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelSupportedProduct

public noncomputable section
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Manifold ContDiff


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ

local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- For either unit weight and homogeneous constant insertions, a nonzero two-ended fundamental-solution integral on a master fixed component forces a common point on that component. Each nonzero end degree is realized by a genus-zero stable map to the master blowup with a marking at that point. -/
@[blueprint "HodgeAtoms.seidelEndsMeet"]
theorem seidelEndsMeet
    (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let exp (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    let J (n : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[n] (res x).1 * (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (res x).2.1 * (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (res x).2.2 * (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    let KM (p : loop[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) :=
      equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
        degree bulk hbulk q (exp m) (borelLoopToRational F[X, I] p)
    letI : LocallyOfFiniteType (Over.mk (𝟙 Pt)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let through (d : D[X, I]) (x : Pt ⟶ (W[X, I]).scheme) :=
      d = 0 ∨ ∃ (n : ℕ) (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 F[X, I])
        (f : Stack.GenusZeroStableMap (W[X, I]).over n c (Over.mk (𝟙 Pt))) (i : Fin n),
        QuotientAddGroup.mk (markedMapPointImageCycle (W[X, I]).structureMap
          f.toStableMap.obj) = d.val ∧
        f.toStableMap.obj.of.obj.ev i ≫ Limits.pullback.fst (W[X, I]).structureMap (𝟙 Pt) = x
    ∀ (a b : BorelCohomologyRing F[X, I] ℂ) (na nb : ℕ),
      (∀ j, j ≠ na → a j = 0) → (∀ j, j ≠ nb → b j = 0) →
      ∀ (j : Fin 3) (m₀ m₁ : BulkMonomial[degree]) (d₀ d₁ : D[X, I]),
      J m₁.2.card (KM (Polynomial.C a) d₀ m₀) (KM (Polynomial.C b) d₁ m₁) j ≠ 0 →
      ∃ x : Over.mk (𝟙 Pt) ⟶ (seidelMasterComponent g (label j)).1,
        through d₀ (x ≫ (seidelMasterComponent g (label j)).2).left ∧
        through d₁ (x ≫ (seidelMasterComponent g (label j)).2).left := by
  classical
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  refine fun a b na nb ha hb j m₀ m₁ d₀ d₁ hne => ?_
  have ends := seidelPairingLocalizationFormulaEnds X I g
  refine ends.elim fun act h => ?_
  refine h.elim fun cont h => ?_
  refine h.elim fun compat h => ?_
  refine h.elim fun fixed h => ?_
  refine h.elim fun dim h => ?_
  refine h.elim fun smooth h => ?_
  refine h.elim fun haus h => ?_
  refine h.elim fun compact h => ?_
  refine h.elim fun betti _ => ?_
  have manifolds :
      let F (j : Fin 3) := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] j)).1
      letI := smooth
      letI := haus
      letI : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (An(F j)) := fun j =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap (F j) (𝟙 (Space(F j)))).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id (F j))).chartedSpace
      ∀ j, IsManifold 𝓘(ℂ, Fin (dim j) → ℂ) ω (An(F j)) := by
    dsimp only
    intro j
    let V := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] j)).1
    let _ : SmoothOfRelativeDimension (dim j) V.hom := smooth j
    let f := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
    exact f.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
      (I := 𝓘(ℂ, Fin (dim j) → ℂ)) (n := ω) f.surjective.hasRightInverse.choose_spec
      (fun _ _ he => ⟨id, contMDiffAt_id, f.injective he, Filter.EventuallyEq.rfl⟩)
  obtain ⟨e, s, hs⟩ := seidelPairingLocalizationFormulaEulerSpec X I r hr hcodim g k hk
  have integrate := seidelNativeComponentIntegral X I r hr hcodim g k hk
    act cont compat fixed dim smooth haus compact betti manifolds e s hs
  let coeff (x : BorelCohomologyRing F[X, I] ℂ) (q' : D[X, I]) (m : BulkMonomial[degree]) :=
    equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
      degree bulk hbulk q' (bulkIndexExponent (d := degree) m)
      (borelLoopToRational F[X, I] (Polynomial.C x))
  let V (l : Fin 3) := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] l)).1
  let inc (l : Fin 3) := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] l)).2
  let Y := W[X, I]
  letI : ModObj (T).X Y.over := g.action
  let hT : IsSplitTorusOver T := ⟨Fin 1, inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let cmp (v : Over Pt) := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap v (𝟙 (Space(v)))).hom
    (isHomeomorph_complexAlgebraicSpaceSchemeMap_id v)
  letI := act
  letI := cont
  letI := smooth
  letI := haus
  letI := compact
  letI := betti
  letI : ∀ l, ChartedSpace (Fin (dim l) → ℂ) (An(V l)) := fun l => (cmp (V l)).chartedSpace
  letI := manifolds
  letI : ∀ l, ChartedSpace (Fin (2 * dim l) → ℝ) (An(V l)) :=
    fun l => complexChartRealCharts (dim l) (An(V l))
  let o := complexChartTauOrientationData (dim j) (An(V j))
  obtain ⟨u, hu, su⟩ := seidelRestrictionSupport X I g degree bulk hbulk a na ha m₀ d₀
  obtain ⟨v, hv, sv⟩ := seidelRestrictionSupport X I g degree bulk hbulk b nb hb m₁ d₁
  let τ := ((homogeneousParameterNegateZ ℂ).trans
    (homogeneousParameterTranslationAlgEquiv ℂ k)).restrictScalars ℚ
  let move (B : Type) [TopologicalSpace B] :=
    Algebra.TensorProduct.congr τ (AlgEquiv.refl (R := ℚ) (A₁ := OrdinaryCohomologyRing B ℚ))
  have natural {B C : Type} [TopologicalSpace B] [TopologicalSpace C] (f : ContinuousMap B C)
      (x : A ⊗[ℚ] OrdinaryCohomologyRing C ℚ) :
      (ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A (move C x) =
        move B ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y =>
      simp only [move, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        LinearMap.baseChange_tmul]
      rfl
  have transport (l : Fin 3) (Z : Over Pt) (h : V l = Z)
      [MulAction ℂˣ (ComplexPoint Z)] [ContinuousSMul ℂˣ (ComplexPoint Z)]
      (triv : ∀ (t : ℂˣ) (x : ComplexPoint Z), t • x = x) :
      let f := (complexAlgebraicSpaceSchemeMap (V l) (𝟙 (Space(V l)))).hom.comp
        (Point.continuousMap (eqToHom h.symm))
      let R := (ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A
      let N := complexifyFixedBorelCoefficients (ComplexPoint Z) triv
      N (R (move (An(V l)) (v l))) = localizedBorelTranslate (ComplexPoint Z) triv k
        (localizedBorelLoopFlip (ComplexPoint Z) (N (R (v l)))) := by
    intro f R N
    rw [show R (move (An(V l)) (v l)) = _ from natural f (v l)]
    generalize R (v l) = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y =>
      have spec := trivialActionLocalizedHom_spec (ComplexPoint Z) triv
      have ht : move (ComplexPoint Z) (a ⊗ₜ[ℚ] y) =
          homogeneousParameterTranslationAlgEquiv ℂ k (homogeneousParameterNegateZ ℂ a) ⊗ₜ[ℚ] y := by
        unfold move
        rw [Algebra.TensorProduct.congr_apply,
          Algebra.TensorProduct.map_tmul]
        rfl
      unfold N
      rw [ht, complexifyFixedBorelCoefficients_tmul, complexifyFixedBorelCoefficients_tmul,
        localizedBorelLoopFlip_trivialAction]
      rw [← spec.2.1, ← spec.2.1, spec.2.2.1]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  have hi := integrate u (fun l => move (An(V l)) (v l))
    (coeff a d₀ m₀) (coeff b d₁ m₁) hu (by
      refine ⟨?_, ?_, ?_⟩
      · exact (transport 0 X.over (seidelMasterComponent_scheme g .X) (fun _ _ => rfl)).trans
          (congrArg (fun x => localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
            (localizedBorelLoopFlip (ComplexPoint X.over) x)) hv.1)
      · exact (transport 1 Zc[X.over, I] (seidelMasterComponent_scheme g .Z) (fun _ _ => rfl)).trans
          (congrArg (fun x => localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
            (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) x)) hv.2.1)
      · exact (transport 2 Blc[X.over, I] (seidelMasterComponent_scheme g .Xt) (fun _ _ => rfl)).trans
          (congrArg (fun x => localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
            (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) x)) hv.2.2)) m₁.2.card j
  rw [← hi] at hne
  obtain ⟨K, hK, pointK, vanishK⟩ := su j
  obtain ⟨L, hL, pointL, vanishL⟩ := sv j
  by_cases hd : Disjoint K L
  · apply False.elim
    apply hne
    have hz := seidelSupportedProduct hK hL hd m₁.2.card
      (u j) (s j) (move (An(V j)) (v j)) vanishK (by
        intro U hU hu
        rw [natural, vanishL U hU hu, map_zero])
    exact (congrArg (localizedFixedBorelIntegral (An(V j)) (2 * dim j) o) hz).trans (map_zero _)
  obtain ⟨z, hzK, hzL⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨(cmp (V j)).symm z, pointK z hzK, pointL z hzL⟩

end HodgeAtoms
