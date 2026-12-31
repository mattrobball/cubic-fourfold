module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.divisor_point

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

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


open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

/-- Before substitution each bulk or divisor derivative of a standard blowup column has common expansion coefficients on the base and every center branch. The regular products are evaluated at the reindexed primary factors with the normal class and phase corrections on the center. -/
@[blueprint "HodgeAtoms.finiteSliceMasterColumns"]
def finiteSliceMasterColumns
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    (bXt : K → Ord[smoothCenterBlowupVariety X I r hr codimension])
    {N : ℕ} (degree : Fin N → ℕ)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun a : Fin N ×ₗ ℕ => 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (R : AlgCat.{0} ℂ) [TopologicalSpace R]
    (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr] [SupercommutativeAlgebra R gr]
    (U : ZMod 2 → Submodule ℂ R) [GradedAlgebra U] (F : ℕ → Ideal R)
    (z a : R) (Q : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → R)
    (b : {k : ℕ // 0 < k} → R) (d : {k : ℕ // 0 < k} → ℕ)
    (ops : LaurentConeBulkOperators R
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 d z a Q b)
    (C : ℕ → ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → R →ₗ[ℂ] ℂ)
    (ψX : (Σ q, ιX q) → K → R) (ψZ : Fin (r - 1) → (Σ q, ιZ q) → K → R) : Prop :=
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
  let g₀ := masterDegenerationGeometryStandard g
  let w4 := divisorChild4Weights X I r hr codimension g₀ g
  let χ (ξ : Ξ₀) := (w4.1 ξ).comp lat.2.1.1.subtype
  let kir := equivariantRestrictionMaps g h cn.2.2.2.2.2.2.2.2.2.2.2.2 r hr
  let betti (Y : SmoothProjectiveComplexVariety) : Sing[Y] ≃ₗ[ℂ] Ord[Y] :=
    DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
  let κX (ξ : Ξ₀) : Sing[X] := (betti X).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ))
  let κT (ξ : Ξ₀) : Sing[Xt] := (betti Xt).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ))
  let κZ (ξ : Ξ₀) : Sing[cn.1] := (betti cn.1).symm (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ))
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
  let sub := blowupSubstitutionCoordinates NX s
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
  let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    let constants := fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1
    let hj : Ord[cn.1] :=
      DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom constants.2.2)
    (if l = 0 ∧ m = 0 then hj else 0) -
      (if l = (0, -stride) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • (1 : Ord[cn.1]) else 0)
  let curve (Y : SmoothProjectiveComplexVariety) (exp : Cur[Y] → Λ × ℤ)
      (c : Multiplicative Cur[Y] → R) : Prop :=
    ∀ β n l m, C n l m (c β) = if n = 0 ∧ l = exp β.toAdd ∧ m = 0 then 1 else 0
  let reg (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ x, φ i = DirectSum.of _ (e i) x)
      (c : Multiplicative Cur[Y] → R) (u : Fin (L + 1) → R)
      (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y])) : Prop :=
    finiteSliceRegularProduct R gr U F Y φ e hφ c u star ∧
      ∀ i n, n ≠ 0 → ∀ l m, C n l m (u i) = 0
  let point (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (u : Fin (L + 1) → R) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) :=
    ∑ i, C 0 l m (u i) • betti Y ((quantumPoincareBasis Y φ).1 i)
  let up (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (u : Fin (L + 1) → R) (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]))
      (δ : R →ₗ[ℂ] R) (y : Sing[Y]) (x : R ⊗[ℂ] Sing[Y]) :=
    ((LinearMap.mulLeft ℂ z) ∘ₗ δ).rTensor Sing[Y] x +
      star ((1 : R) ⊗ₜ[ℂ] y + δ.rTensor Sing[Y]
        (∑ i, u i ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i)) x
  ∀ (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
    (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
    (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
    (cX : Multiplicative Cur[X] → R) (uX : Fin (LX + 1) → R)
    (mX : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]))
    (cXt : Multiplicative Cur[Xt] → R) (uXt : Fin (LXt + 1) → R)
    (mXt : (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]))
    (cZ : Multiplicative Cur[cn.1] → R) (uZ : Fin (r - 1) → Fin (LZ + 1) → R)
    (mZ : Fin (r - 1) → (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1])),
    curve X (fun β => la (ex.1 β)) cX →
    curve Xt (fun β => la (ex.2.1 β)) cXt →
    curve cn.1 (fun β => scale (ex.2.2 β)) cZ →
    reg X φXq eXq hφXq cX uX mX →
    reg Xt φXtq eXtq hφXtq cXt uXt mXt →
    (∀ j, reg cn.1 φZq eZq hφZq cZ (uZ j) (mZ j)) →
    FourierCoefficientReindex la P.source.primary (point X φXq uX) →
    FourierCoefficientReindex la P.blowup.primary (point Xt φXtq uXt) →
    (∀ j, FourierCoefficientReindex scale (P.center j).primary
      (fun l m => point cn.1 φZq (uZ j) l m - shift j l m)) →
    let cols (δ : R →ₗ[ℂ] R) (t : Sing[Xt]) (x : Sing[X]) (y : Sing[cn.1]) :=
      ∀ k : K, ∃ v : K → R,
        up Xt φXtq uXt mXt δ t (1 ⊗ₜ[ℂ] basisT k) = ∑ k', v k' ⊗ₜ[ℂ] basisT k' ∧
        up X φXq uX mX δ x (∑ i, ψX i k ⊗ₜ[ℂ] basisX i) =
          ∑ i, (∑ k', v k' * ψX i k') ⊗ₜ[ℂ] basisX i ∧
        ∀ j, up cn.1 φZq (uZ j) (mZ j) δ y (∑ i, ψZ j i k ⊗ₜ[ℂ] basisZ i) =
          ∑ i, (∑ k', v k' * ψZ j i k') ⊗ₜ[ℂ] basisZ i
    (∀ n, cols (ops.bulkDerivative n) 0 0 0) ∧
    ∀ ξ, cols (ops.curveDerivation (χ ξ) (w4.2.2 ξ)) (κT ξ) (κX ξ) (κZ ξ)

end HodgeAtoms
