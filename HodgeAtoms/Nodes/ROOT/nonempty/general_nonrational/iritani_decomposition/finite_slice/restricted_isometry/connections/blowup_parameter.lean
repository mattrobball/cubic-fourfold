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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.generator_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.loop_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api

/-!
The substitution to a canonical chart sends the coordinates read from the blowup chart of the
master to the admissible parameter of the blowup.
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
/-- The substitution to a canonical chart sends the coordinates read from the blowup chart of the
master to the admissible parameter of the blowup. -/
theorem finiteSlice_blowup_parameter :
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
      (pXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (m : 𝔸 = Rτ),
    ∑ l, (quantumPoincareBasis Xt φXtq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pXt l =
      ∑ k : K, (DFinsupp.mapRange
        (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
        (fun _ => map_zero _) (bXt k) : Sing[Xt]) ⊗ₜ[ℂ]
          (eqToIso m).toAlgEquiv.symm (targetGenerators.2.2.2 (τIndex k)) →
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let C := productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm
    let ρ : R →ₐ[ℂ] 𝔸 := (eqToIso m).toAlgEquiv.symm.toAlgHom.comp σ
    ∀ (pt : Λ × ℤ → (J →₀ ℕ) → HT) (u : Fin (LXt + 1) → R),
      (∀ l m, pt (la l) m = P.blowup.primary l m) →
      (∀ l m, l ∉ Set.range la → pt l m = 0) →
      (∀ i n l m, C n l m (u i) =
        if n = 0 then ((quantumPoincareBasis Xt φXtq).1.map betti[Xt]).repr (pt l m) i else 0) →
      ∀ i, ρ (u i) = pXt.1.1 i := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column hcdl hcdr hcoll hcolr parity b one degree hb1 hbdeg P hP bXt hbXt ω
    enum τIndex hmono dτ hdτ d degD wtD data hdata wtDτ dataτ hdataτ
    R Rτ Aτ energy VSeries mirror T generator V hV0 hVT hTV
    coords sourceGenerators targetGenerators EvenIndexτ OddIndexτ Bulkτ weightτ coeffτ hasSeries
    v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hG
    g₀ hg₀ lat₀ ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr k₁ k₂ 𝒜 k₃ Fil AX hAX AXt hAXt LX φXq eXq hφXq
    hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    pXt m hcoord ex la C ρ pt u hpt hpoff hu
  with_reducible_and_instances
    have hcf := @finiteSlice_chart_facts X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ
      N _ _ instK orderK columnDegree column hcdl hcdr hcoll hcolr b one degree hb1 hbdeg P hP
      bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ V hV0 hVT hTV
    revert hcf
    rintro ⟨-, -, hpos, hfin, hcoords, hpar, hV0', hVpar⟩
    have hm0 := @finiteSlice_mirror_coefficients X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX
      hUnitZ N instK orderK b one degree hb1 hbdeg P hP bXt ω
    revert hm0
    rintro ⟨hblow, -, -⟩
    have hblow' := hblow pt hpt hpoff
    revert hblow'
    rintro ⟨hvan, hcoeff⟩
    have hs0 := finiteSlice_stride r hr
    revert hs0
    rintro ⟨hstride, -⟩
    have hw : ∀ n, bulk degree (enum n) = 2 - (d n : ℤ) := by
      intro n
      show 2 - (degree (Prod.fst (enum n)) : ℤ) - 2 * ((Prod.snd (enum n) : ℕ) : ℤ) =
        2 - ((degree (Prod.fst (enum n)) + 2 * Prod.snd (enum n) : ℕ) : ℤ)
      push_cast
      ring
  have hf : ∀ (i : K) (β : D) (n : K →₀ ℕ) (k : ℤ),
      (((T i).coeff β).coeff n).coeff k =
        finiteSliceRestrictionCoefficient parity coords
          (fun m => (bXt.map betti[Xt].symm).repr (betti[Xt].symm (pt (β.val, stride * k) m)) i) n := by
    intro i β n k
    refine (hcoeff i β n k).trans
      (congrArg (fun f => finiteSliceRestrictionCoefficient parity coords f n) ?_)
    funext m
    have hrepr : (bXt.map betti[Xt].symm).repr (betti[Xt].symm (pt (β.val, stride * k) m)) i =
        bXt.repr (pt (β.val, stride * k) m) i := by
      simp [Module.Basis.map_repr]
    exact hrepr.symm
  have hbetti : ∀ y : HT, betti[Xt]
      (DFinsupp.mapRange (fun q x => (cochainModelComparison ℂ
        (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x) (fun _ => map_zero _) y) = y := by
    intro y
    ext q
    simp [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, DFinsupp.mapRange_apply]
  have hmap : ∀ k : K,
      (DFinsupp.mapRange (fun q x => (cochainModelComparison ℂ
        (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
        (fun _ => map_zero _) (bXt k) : Sing[Xt]) = (bXt.map betti[Xt].symm) k := by
    intro k
    rw [Module.Basis.map_apply]
    have h := LinearEquiv.symm_apply_apply betti[Xt]
      (DFinsupp.mapRange (fun q x => (cochainModelComparison ℂ
        (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x) (fun _ => map_zero _) (bXt k))
    rw [hbetti] at h
    exact h.symm
  have hu' : ∑ l, (quantumPoincareBasis Xt φXtq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pXt l
      = ∑ i : K, (bXt.map betti[Xt].symm) i ⊗ₜ[ℂ]
          (eqToIso m).toAlgEquiv.symm (targetGenerators.2.2.2 (τIndex i)) := by
    rw [hcoord]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ⊗ₜ[ℂ] (eqToIso m).toAlgEquiv.symm (targetGenerators.2.2.2 (τIndex i)))
        (hmap i)
  have ht : ∀ i, targetGenerators.2.2.2 (τIndex i) ∈ Aτ ∧
      hasSeries (generator i) (targetGenerators.2.2.2 (τIndex i)) := by
    intro i
    exact @finiteSlice_generator_series du laur D _ degD wtDτ dτ dataτ energy K _ _ parity
      columnDegree τIndex hdτ stride hstride i
  with_reducible_and_instances
    have key := @finiteSlice_point_image du laur D _ Λ _ (fun β => β.val) Subtype.val_injective
      degD degD wtD wtDτ d dτ data dataτ energy hpos hfin K J instK orderK _ parity columnDegree
      hpar τIndex hmono hdτ enum (bulk degree) hw coords hcoords
      (blowupLaurent_toLoopSeries_exists (r : ℤ)) stride hstride V hV0' hVpar
      (fun i => (v i).val) σ (fun i => (v i).2) hv hσsc hσβ hσb hσtr
      𝔸 _ _ _ _ _ _ (eqToIso m).toAlgEquiv _ _ _ _ _ _ (quantumPoincareBasis Xt φXtq).1
      (bXt.map betti[Xt].symm) betti[Xt] pt u T generator
      (fun i => targetGenerators.2.2.2 (τIndex i))
      (ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pXt)
      hu (fun β m k hk => hvan β m k hk) hf hVT ht hu'
  intro i
  have hki := key i
  show (eqToIso m).toAlgEquiv.symm (σ (u i)) = pXt.1.1 i
  rw [hki, AlgEquiv.symm_apply_apply]
  exact congrFun (ParameterSubstitutionData.coordinates_def (p := pXt)) i

end HodgeAtoms
