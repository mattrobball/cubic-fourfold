module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.chart_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.mirror_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.graded_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.loop_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api

/-!
The substitution to a canonical chart sends the coordinates read from the center chart of the
master to the admissible parameter of the center.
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
/-- The substitution to a canonical chart sends the coordinates read from the center chart of the
master to the admissible parameter of the center. -/
theorem finiteSlice_center_parameter :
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
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))],
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : AlgebraicGeometry.IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Ct := lat.2.1.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates NX s
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let toCenter : HZ →ₐ[ℂ] HC := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HC := toCenter (DirectSum.of _ i.1 (bZ i.1 i.2))
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    ∀ (columnDegree : K → ℕ) (column : K → H),
      (∀ i : IX, columnDegree (.inl i) = i.1) →
      (∀ (j : Fin (r - 1)) (i : IZ), columnDegree (.inr ⟨i.1, (j, i.2)⟩) = 2 * j.val + i.1 + 2) →
      (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ (j : Fin (r - 1)) (i : IZ), column (.inr ⟨i.1, (j, i.2)⟩) =
        DirectSum.of _ (2 * j.val + i.1 + 2) (c.2.1 i.1 j i.2)) →
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P) →
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, bXt i = DirectSum.of _ (columnDegree i)
            (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
              ((column i) (columnDegree i)))) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (enum : {n : ℕ // 0 < n} ≃ J)
            (τIndex : K ↪ {n : ℕ // 0 < n}),
            StrictMono τIndex →
            ∀ (dτ : {n : ℕ // 0 < n} → ℕ), (∀ i, dτ (τIndex i) = columnDegree i) →
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = ⟨D, degD, wtD, data⟩ →
              ∀ (wtDτ : D →+ ℝ)
                (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtDτ dτ),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ = ⟨D, degD, wtDτ, dataτ⟩ →
              let R := coneBulkCompletedAlgebra data
              let Rτ := coneBulkCompletedAlgebra dataτ
              let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
              let energy := masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
              let VSeries := TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
                D energy
              let mirror := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b one degree hb1 hbdeg P hP bXt ω
              let T := mirror.1
              let generator (i : K) : VSeries :=
                TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
              ∀ (V : K → VSeries),
                (∀ i k, (((V i).coeff 0).coeff 0).coeff k = 0) →
                (∀ i, NovikovSuperSubstitution parity energy V (T i) (generator i)) →
                (∀ i, NovikovSuperSubstitution parity energy T (V i) (generator i)) →
                    let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
                      hUnitX hUnitZ N b
                    let sourceGenerators := laurentConeBulkGenerators du laur D degD wtD d data
                    let targetGenerators := laurentConeBulkGenerators du laur D degD wtDτ dτ dataτ
                    let EvenIndexτ := {n : {n : ℕ // 0 < n} // Even (dτ n)}
                    let OddIndexτ := {n : {n : ℕ // 0 < n} // Odd (dτ n)}
                    let Bulkτ := (EvenIndexτ →₀ ℕ) × Finset OddIndexτ
                    -- the degree of a monomial in the coordinates `b_n` of degree `2 - dτ n`
                    let weightτ (ν : Bulkτ) : ℤ :=
                      ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) +
                        ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))
                    let coeffτ (y : Rτ) (β : D) (ν : Bulkτ) (z : ℕ) (k : ℤ) : ℂ :=
                      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
                    -- `y` has the coefficients of the series `u` (no `z`, exponents scaled by `stride`)
                    let hasSeries (u : VSeries) (y : Rτ) : Prop :=
                      ∀ (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
                        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
                        let n' := Finsupp.mapDomain τIndex n
                        coeffτ y β
                            (n'.subtypeDomain (fun j => Even (dτ j)),
                              n'.support.subtype (fun j => Odd (dτ j))) z k =
                          if z = 0 ∧ stride ∣ k then
                            ((u.coeff β).coeff n).coeff (k / stride) else 0
                    ∀ (v : K → {x : Rτ // x ∈ Aτ}) (σ : R →ₐ[ℂ] Rτ),
                      (∀ i, hasSeries (V i) (v i).val) →
                      (∀ x, σ (laurentConeBulkScalar du laur D degD wtD d data x) =
                        laurentConeBulkScalar du laur D degD wtDτ dτ dataτ x) →
                      (∀ β : D, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) →
                      (∀ a, σ (sourceGenerators.2.2.2 a) =
                        ∑ i : K, coords i (enum a) • (v i).val) →
                      (∀ n, ∃ m, ∀ x : R,
                        ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
                    ∀ (gr₀ : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr₀]
                      [SupercommutativeAlgebra R gr₀] (U₀ : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U₀] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ U₀ F₀ →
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
      (j : Fin (r - 1)) (pZ : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ))
      (m : 𝔸 = Rτ) (uSeriesZ : IZ → VSeries) (tZ : IZ → Rτ),
    (∀ i, NovikovSuperSubstitution parity energy V (mirror.2.2 j i) (uSeriesZ i)) →
    (∀ i, tZ i ∈ Aτ ∧ hasSeries (uSeriesZ i) (tZ i)) →
    ∑ l, (quantumPoincareBasis cn.1 φZq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pZ l =
      ∑ i : IZ, (DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q))
        i.1 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2))) : Sing[cn.1])
          ⊗ₜ[ℂ] (eqToIso m).toAlgEquiv.symm (tZ i) →
    let ex := masterFourierNovikovExponents X I r hr codimension g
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
    let C := productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm
    let ρ : R →ₐ[ℂ] 𝔸 := (eqToIso m).toAlgEquiv.symm.toAlgHom.comp σ
    ∀ (pt : Λ × ℤ → (J →₀ ℕ) → HC) (u : Fin (LZ + 1) → R),
      (∀ l m, pt (scale l) m = (P.center j).primary l m + shift j (scale l) m) →
      (∀ l m, l ∉ Set.range scale → pt l m = shift j l m) →
      (∀ i n l m, C n l m (u i) =
        if n = 0 then ((quantumPoincareBasis cn.1 φZq).1.map betti[cn.1]).repr (pt l m) i else 0) →
      ∀ i, ρ (u i) = pZ.1.1 i := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column hcdl hcdr hcoll hcolr parity b one degree hb1 hbdeg P hP bXt hbXt ω
    enum τIndex hmono dτ hdτ d degD wtD data hdata wtDτ dataτ hdataτ
    R Rτ Aτ energy VSeries mirror T generator V hV0 hVT hTV
    coords sourceGenerators targetGenerators EvenIndexτ OddIndexτ Bulkτ weightτ coeffτ hasSeries
    v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hG
    g₀ hg₀ lat₀ ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr k₁ k₂ 𝒜 k₃ Fil AZ hAZ LZ φZq eZq hφZq
    hunitZq jZ hjZ hdZ j pZ m uSeriesZ tZ hsub hser hcoord ex scale shift C ρ pt u hpt hpoff hu
  with_reducible_and_instances
    have hcf := @finiteSlice_chart_facts X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ
      N _ _ instK orderK columnDegree column hcdl hcdr hcoll hcolr b one degree hb1 hbdeg P hP
      bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ V hV0 hVT hTV
    revert hcf
    rintro ⟨-, -, hpos, hfin, hcoords, hpar, hV0', hVpar⟩
    have hm0 := @finiteSlice_mirror_coefficients X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX
      hUnitZ N instK orderK b one degree hb1 hbdeg P hP bXt ω
    revert hm0
    rintro ⟨-, -, hcen⟩
    have hc0 := hcen j pt hpt hpoff
    revert hc0
    rintro ⟨hvan, hcoeff⟩
    have hTop1 : TopCat.ofHom (Point.continuousMap cn.2.1.hom) ≫
        TopCat.ofHom (Point.continuousMap cn.2.1.inv) = 𝟙 _ := by
      ext z
      simp [Point.continuousMap, ← Point.map_comp_apply, cn.2.1.hom_inv_id]
    have hTop2 : TopCat.ofHom (Point.continuousMap cn.2.1.inv) ≫
        TopCat.ofHom (Point.continuousMap cn.2.1.hom) = 𝟙 _ := by
      ext z
      simp [Point.continuousMap, ← Point.map_comp_apply, cn.2.1.inv_hom_id]
    have hg0 := @finiteSlice_graded_basis (fun q => ιZ q)
      (fun q => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)
      (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q)
      _ _ _ _ _ _ _
      (fun q => (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) q).toLinearEquiv)
      (fun q => LinearEquiv.ofLinear
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) q).hom
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) q).hom
        (by
          ext x
          have e : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) q) ≫
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) q) =
              𝟙 _ := by
            rw [← TopCat.singularCohomologyMap_comp, hTop2, TopCat.singularCohomologyMap_id]
          rw [← ModuleCat.hom_comp, e]
          rfl)
        (by
          ext x
          have e : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) q) ≫
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) q) =
              𝟙 _ := by
            rw [← TopCat.singularCohomologyMap_comp, hTop1, TopCat.singularCohomologyMap_id]
          rw [← ModuleCat.hom_comp, e]
          rfl))
      bZ
    revert hg0
    rintro ⟨B, hB, hgrepr⟩
    have hs0 := finiteSlice_stride r hr
    revert hs0
    rintro ⟨hstride, -⟩
    have hw : ∀ n, bulk degree (enum n) = 2 - (d n : ℤ) := by
      intro n
      show 2 - (degree (Prod.fst (enum n)) : ℤ) - 2 * ((Prod.snd (enum n) : ℕ) : ℤ) =
        2 - ((degree (Prod.fst (enum n)) + 2 * Prod.snd (enum n) : ℕ) : ℤ)
      push_cast
      ring
  have hf : ∀ (i : IZ) (β : D) (n : K →₀ ℕ) (k : ℤ),
      (((mirror.2.2 j i).coeff β).coeff n).coeff k =
        finiteSliceRestrictionCoefficient parity coords
          (fun m => B.repr (betti[cn.1].symm (pt (β.val, stride * k) m)) i) n := by
    intro i β n k
    refine (hcoeff i β n k).trans
      (congrArg (fun f => finiteSliceRestrictionCoefficient parity coords f n) ?_)
    funext m
    exact (hgrepr (pt (β.val, stride * k) m) i).symm
  have hu' : ∑ l, (quantumPoincareBasis cn.1 φZq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pZ l
      = ∑ i : IZ, B i ⊗ₜ[ℂ] (eqToIso m).toAlgEquiv.symm (tZ i) := by
    rw [hcoord]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ⊗ₜ[ℂ] (eqToIso m).toAlgEquiv.symm (tZ i)) (hB i).symm
  with_reducible_and_instances
    have key := @finiteSlice_point_image du laur D _ Λ _ (fun β => β.val) Subtype.val_injective
      degD degD wtD wtDτ d dτ data dataτ energy hpos hfin K J instK orderK _ parity columnDegree
      hpar τIndex hmono hdτ enum (bulk degree) hw coords hcoords
      (blowupLaurent_toLoopSeries_exists (r : ℤ)) stride hstride V hV0' hVpar
      (fun i => (v i).val) σ (fun i => (v i).2) hv hσsc hσβ hσb hσtr
      𝔸 _ _ _ _ _ _ (eqToIso m).toAlgEquiv _ _ _ _ _ _ (quantumPoincareBasis cn.1 φZq).1 B betti[cn.1] pt u
      (fun i => mirror.2.2 j i) uSeriesZ tZ
      (ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pZ)
      hu (fun β m k hk => hvan β m k hk) hf hsub hser hu'
  intro i
  have hki := key i
  show (eqToIso m).toAlgEquiv.symm (σ (u i)) = pZ.1.1 i
  rw [hki, AlgEquiv.symm_apply_apply]
  exact congrFun (ParameterSubstitutionData.coordinates_def (p := pZ)) i

end HodgeAtoms
