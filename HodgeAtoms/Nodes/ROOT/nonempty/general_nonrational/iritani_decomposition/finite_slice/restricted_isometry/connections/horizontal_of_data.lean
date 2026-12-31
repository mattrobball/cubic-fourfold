module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.source_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.source_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.source_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.pullback_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal_of_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.graded_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns.api

/-!
The passage from the master columns to the horizontal matrix of a canonical chart, over an arbitrary
master ring with its derivations and a given substitution to the chart.
-/

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.over Y).hom
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of
  (ComplexPoint (SmoothProjectiveComplexVariety.over Y))) n
local notation "betti[" Y "]" => DirectSum.congrLinearEquiv fun n =>
  (cochainModelComparison ℂ (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y)))
    n).toLinearEquiv

attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp

set_option backward.defeqAttrib.useBackward true in
/-- Given the substitution of a master ring to a canonical chart, the transfer of its derivations, and
the regular quantum products of the source, the blowup and the center with their images in the chart,
the matrix of the master columns is horizontal in the chart. -/
theorem finiteSlice_horizontal_of_data :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    {K : Type} [Fintype K]
    (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    {N : ℕ} (degree : Fin N → ℕ)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp),
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let D := lat.2.1.1
  let IX := Σ q, ιX q
  let IZ := Σ q, ιZ q
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let cn := masterCenterNormalData X I r hr codimension
  let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let basisX (i : IX) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv.hom (bX i.1 i.2))
  let basisZ (i : IZ) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
  let basisT (k : K) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) n :=
    DFinsupp.mapRange
      (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
      (fun _ => map_zero _) (bXt k)
  let J := Fin N ×ₗ ℕ
  let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
  let sub := blowupSubstitutionCoordinates NX s
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
  let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : J →₀ ℕ) : HC :=
    letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    let hj : HC :=
      DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
          (fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1
            cn.2.2.2.2.2.1).2.2)
    (if l = 0 ∧ m = 0 then hj else 0) -
      (if l = (0, -stride) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • (1 : HC) else 0)
  ∀ (R : AlgCat.{0} ℂ) [TopologicalSpace R]
    (gr₀ : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr₀] [SupercommutativeAlgebra R gr₀]
    (U₀ : ZMod 2 → Submodule ℂ R) [GradedAlgebra U₀] (F₀ : ℕ → Ideal R)
    (z a : R) (Q : D → R) (b : {k : ℕ // 0 < k} → R) (d : {k : ℕ // 0 < k} → ℕ)
    (opsR : LaurentConeBulkOperators R D d z a Q b)
    (C : ℕ → (Λ × ℤ) → (J →₀ ℕ) → R →ₗ[ℂ] ℂ)
    (_ : ∀ (a₀ : Λ) (k₀ : ℤ) (x y : R),
      (∀ n l m, ((n = 0 ∧ l = (a₀, k₀) ∧ m = 0) → C n l m x = 1) ∧
        (¬(n = 0 ∧ l = (a₀, k₀) ∧ m = 0) → C n l m x = 0)) →
      (∀ n l m, ((n = 0 ∧ l = (a₀, k₀) ∧ m = 0) → C n l m y = 1) ∧
        (¬(n = 0 ∧ l = (a₀, k₀) ∧ m = 0) → C n l m y = 0)) →
      x = y)
    (ψX : IX → K → R) (ψZ : Fin (r - 1) → IZ → K → R),
    finiteSliceMasterColumns X I r hr codimension g h bX bZ bXt degree P R gr₀ U₀ F₀
      z a Q b d opsR C ψX ψZ →
  ∀ (g₀ : degenerationGeometry X.over I (standardProjectiveLineScalingAction S)),
    g₀ = masterDegenerationGeometryStandard g →
    let lat₀ := equivariantCurveLattice ℂ X.over I r hr codimension _ g₀
    ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ lat₀.2.1.2.1, x ≠ 0 → 0 < ℓX x)
      (hiX : ℓX ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.1, 0 ≤ f c.val})
      (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ lat₀.2.1.2.2, x ≠ 0 → 0 < ℓXt x)
      (hiXt : ℓXt ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.2, 0 ≤ f c.val}),
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr codimension _ g₀ ω
      ℓX hℓX ℓXt hℓXt dτ).2.2.2.1
    ∀ (gr : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing gr]
      [SupercommutativeAlgebra 𝔸 gr]
      (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜] (Fil : ℕ → Ideal 𝔸)
      (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
      (AXt : InvertibleSheaf Xt.scheme) (hAXt : IsAmple Xt.scheme AXt)
      (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
      (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
      (hdX : ∀ i, dτ (jX i) = eXq i)
      (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
      (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
      (hdXt : ∀ i, dτ (jXt i) = eXtq i)
      (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
      (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
      (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
      (hdZ : ∀ i, dτ (jZ i) = eZq i)
      (τ𝔸 : TopologicalSpace 𝔸) (z𝔸 a𝔸 : 𝔸) (Q𝔸 : lat₀.2.1.1 → 𝔸)
      (b𝔸 : {k : ℕ // 0 < k} → 𝔸)
      (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr codimension
        _ g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZq eZq hφZq hunitZq
        dτ jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸)
      (ops : @LaurentConeBulkOperators 𝔸 _ _ τ𝔸 lat₀.2.1.1 _ dτ z𝔸 a𝔸 Q𝔸 b𝔸)
      (hbgrade : ∀ k, b𝔸 k ∈ gr (2 - (dτ k : ℤ), (dτ k : ZMod 2)))
      (pXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pX : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ)),
    ∀ [Nontrivial 𝔸] (ρ : R →ₐ[ℂ] 𝔸) (supp : Finset {a : ℕ // 0 < a}),
    (∀ k, ∃ w : {a : ℕ // 0 < a} → 𝔸,
                        (∀ i ∈ supp, z𝔸 * w i = w i * z𝔸) ∧
                        ∀ x, ops.bulkDerivative (τIndex k) (ρ x) =
                          ∑ j ∈ supp, w j * ρ (opsR.bulkDerivative j x)) →
    (∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2,
                        ∃ w : {a : ℕ // 0 < a} → 𝔸,
                        (∀ i ∈ supp, z𝔸 * w i = w i * z𝔸) ∧
                        ∀ x, ops.curveDerivation
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.1 ξ)
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.2 ξ) (ρ x) =
                          ρ (opsR.curveDerivation
                            (((divisorChild4Weights X I r hr codimension g₀ g).1 ξ).comp
                              lat.2.1.1.subtype)
                            ((divisorChild4Weights X I r hr codimension g₀ g).2.2 ξ) x) +
                          ∑ j ∈ supp, w j * ρ (opsR.bulkDerivative j x)) →
    (∀ m, ∃ n, ∀ x ∈ F₀ n, ρ x ∈ Fil m) →
    (∀ i x, x ∈ U₀ i → ρ x ∈ 𝒜 i) →
    (∀ i x, x ∈ 𝒜 i → ops.parity x = (-1 : ℤ) ^ i.val • x) →
    ρ z = z𝔸 →
    (∃ (c : Multiplicative Cur[X] → R) (u : Fin (LX + 1) → R)
      (star : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X])),
      (∀ β n l m, C n l m (c β) = if n = 0 ∧ l = la (ex.1 β.toAdd) ∧ m = 0 then 1 else 0) ∧
      finiteSliceRegularProduct R gr₀ U₀ F₀ X φXq eXq hφXq c u star ∧
      (∀ i n, n ≠ 0 → ∀ l m, C n l m (u i) = 0) ∧
      FourierCoefficientReindex la P.source.primary (fun l m =>
        ∑ i, C 0 l m (u i) • betti[X] ((quantumPoincareBasis X φXq).1 i)) ∧
      (∀ β : Cur[X], ρ (c (Multiplicative.ofAdd β)) =
        ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr codimension
            (standardProjectiveLineScalingAction S) g₀ ω ℓX hℓX ℓXt hℓXt dτ).2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr codimension g₀ ω ℓX hℓX hiX ℓXt hℓXt hiXt dτ
            AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
            LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt).1)
          (actualZBulkCurveMonomial X AX hAX LX φXq eXq hφXq hunitXq β)) ∧
      ∀ i, ρ (u i) = pX.1.1 i) →
    (∃ (c : Multiplicative Cur[Xt] → R) (u : Fin (LXt + 1) → R)
      (star : (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt])),
      (∀ β n l m, C n l m (c β) = if n = 0 ∧ l = la (ex.2.1 β.toAdd) ∧ m = 0 then 1 else 0) ∧
      finiteSliceRegularProduct R gr₀ U₀ F₀ Xt φXtq eXtq hφXtq c u star ∧
      (∀ i n, n ≠ 0 → ∀ l m, C n l m (u i) = 0) ∧
      FourierCoefficientReindex la P.blowup.primary (fun l m =>
        ∑ i, C 0 l m (u i) • betti[Xt] ((quantumPoincareBasis Xt φXtq).1 i)) ∧
      (∀ β : Cur[Xt], ρ (c (Multiplicative.ofAdd β)) =
        ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr codimension
            (standardProjectiveLineScalingAction S) g₀ ω ℓX hℓX ℓXt hℓXt dτ).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr codimension g₀ ω ℓX hℓX hiX ℓXt hℓXt hiXt dτ
            AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
            LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt).2)
          (actualZBulkCurveMonomial Xt AXt hAXt LXt φXtq eXtq hφXtq hunitXtq β)) ∧
      ∀ i, ρ (u i) = pXt.1.1 i) →
    (∀ j, ∃ (c : Multiplicative Cur[cn.1] → R) (u : Fin (LZ + 1) → R)
      (star : (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1])),
      (∀ β n l m, C n l m (c β) = if n = 0 ∧ l = scale (ex.2.2 β.toAdd) ∧ m = 0 then 1 else 0) ∧
      finiteSliceRegularProduct R gr₀ U₀ F₀ cn.1 φZq eZq hφZq c u star ∧
      (∀ i n, n ≠ 0 → ∀ l m, C n l m (u i) = 0) ∧
      FourierCoefficientReindex scale (P.center j).primary (fun l m =>
        ∑ i, C 0 l m (u i) • betti[cn.1] ((quantumPoincareBasis cn.1 φZq).1 i) - shift j l m) ∧
      (∀ β : Cur[cn.1], ρ (c (Multiplicative.ofAdd β)) =
        centerCoefficientExtensionHom X cn.1 I cn.2.1 r hr codimension
          (standardProjectiveLineScalingAction S) g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
          AZ hAZ LZ φZq eZq hφZq hunitZq dτ jZ hjZ hdZ ℓX hℓX ℓXt hℓXt
          (actualZBulkCurveMonomial cn.1 AZ hAZ LZ φZq eZq hφZq hunitZq β)) ∧
      ∀ i, ρ (u i) = (pZ j).1.1 i) →
    ∀ (ψX' : IX → K → 𝔸) (ψZ' : Fin (r - 1) → IZ → K → 𝔸),
    (∀ i k, ψX' i k = ρ (ψX i k)) → (∀ j i k, ψZ' j i k = ρ (ψZ j i k)) →
    let pull := admissibleParameterPullback X cn.1 I cn.2.1 r hr codimension
      g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ
      gr 𝒜 Fil g h AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
      τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
    letI : TopologicalSpace 𝔸 := τ𝔸
    finiteSliceHorizontal basisT basisX ψX'
      (fun α => (pull.2.1 pXt).1 (τIndex α)) (fun α => (pull.1 pX).1 (τIndex α))
      (pull.2.1 pXt).2 (pull.1 pX).2 ∧
    ∀ j, finiteSliceHorizontal basisT basisZ (ψZ' j)
      (fun α => (pull.2.1 pXt).1 (τIndex α)) (fun α => (pull.2.2 (pZ j)).1 (τIndex α))
      (pull.2.1 pXt).2 (pull.2.2 (pZ j)).2 := by
  refine @fun X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ i₃ i₄ K i₅ bXt N degree P τIndex dτ ω
    R topR gr₀ j₁ j₂ U₀ j₃ F₀ z a Q b d opsR C hCu ψX ψZ hcols
    g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
    AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
    LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
    τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade pXt pX pZ hnt ρ supp hB hC hfil hpU hpa hz => ?_
  subst hg₀
  rintro ⟨cX, uX, mX, hcX, hsX, hnX, hFX, hGX, hRX⟩ ⟨cXt, uXt, mXt, hcXt, hsXt, hnXt, hFXt, hGXt, hRXt⟩ hZ
    ψX' ψZ' hψX hψZ
  choose cZ uZ mZ hcZ hsZ hnZ hFZ hGZ hRZ using hZ
  have hcc : ∀ j, cZ j = cZ ⟨0, by omega⟩ := fun j => funext fun β =>
    hCu _ _ _ _
      (fun n l m => ⟨fun h => (hcZ j β n l m).trans (if_pos h),
        fun h => (hcZ j β n l m).trans (if_neg h)⟩)
      (fun n l m => ⟨fun h => (hcZ _ β n l m).trans (if_pos h),
        fun h => (hcZ _ β n l m).trans (if_neg h)⟩)
  have hcBD := (finiteSliceMasterColumns_iff ..).1 hcols LX φXq eXq hφXq hunitXq
    LXt φXtq eXtq hφXtq hunitXtq LZ φZq eZq hφZq hunitZq cX uX mX cXt uXt mXt (cZ ⟨0, by omega⟩) uZ mZ
    hcX hcXt (hcZ ⟨0, by omega⟩) ⟨hsX, hnX⟩ ⟨hsXt, hnXt⟩ (fun j => ⟨hcc j ▸ hsZ j, hnZ j⟩) hFX hFXt hFZ
  have hq := @finiteSlice_pullback_components X I i₁ i₂ r hr codimension g h dτ ω
    _ rfl ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
    AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
    LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
    τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade pXt pX pZ
  let cn := masterCenterNormalData X I r hr codimension
  let bT : Module.Basis K ℂ (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over)) n) :=
    bXt.map (DirectSum.congrLinearEquiv fun n => (cochainModelComparison ℂ (TopCat.of
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over)) n).toLinearEquiv).symm
  refine ⟨?_, fun j => ?_⟩
  · exact finiteSlice_horizontal_of_regular X cn.1 I cn.2.1 r hr codimension _ ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ R gr₀ U₀ F₀ gr 𝒜 Fil ρ hfil hpU
      ops𝔸 hpa _ _ z hz supp (fun j => opsR.bulkDerivative j) _ τIndex hB hC
      pXt hsXt hGXt hRXt hq.2.1 (fun ξ n hn => finiteSlice_graded_symm_of_ne _ 2 _ n hn)
      pX hsX hGX hRX hq.1 (fun ξ n hn => finiteSlice_graded_symm_of_ne _ 2 _ n hn)
      bT _ (fun k => finiteSlice_graded_symm _ (bXt k)) _ (ψX)
      (fun ξ k => (hcBD.2 ξ k).imp fun _ hs => ⟨hs.1, hs.2.1⟩)
      (fun n k => (hcBD.1 n k).imp fun _ hs => ⟨hs.1, hs.2.1⟩) _ (hψX)
  · exact finiteSlice_horizontal_of_regular X cn.1 I cn.2.1 r hr codimension _ ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ R gr₀ U₀ F₀ gr 𝒜 Fil ρ hfil hpU
      ops𝔸 hpa _ _ z hz supp (fun j => opsR.bulkDerivative j) _ τIndex hB hC
      pXt hsXt hGXt hRXt hq.2.1 (fun ξ n hn => finiteSlice_graded_symm_of_ne _ 2 _ n hn)
      (pZ j) (hsZ j) (hGZ j) (hRZ j) (hq.2.2 j) (fun ξ n hn => finiteSlice_graded_symm_of_ne _ 2 _ n hn)
      bT _ (fun k => finiteSlice_graded_symm _ (bXt k)) _ (ψZ j)
      (fun ξ k => (hcBD.2 ξ k).imp fun _ hs => ⟨hs.1, hs.2.2 j⟩)
      (fun n k => (hcBD.1 n k).imp fun _ hs => ⟨hs.1, hs.2.2 j⟩) _ (hψZ j)

end HodgeAtoms
