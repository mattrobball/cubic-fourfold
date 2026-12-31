module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.curve_determined
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.completed_nontrivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.source_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.blowup_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal_of_data

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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

attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp

set_option backward.defeqAttrib.useBackward true in
/-- For one homogeneous structure on the master completion, a matrix satisfying the master column
equations pulls back along the inverse mirror substitution to a horizontal matrix in every canonical
presentation. -/
theorem finiteSlice_specialization_of_columns :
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
                    ∀ (gr₀ : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr₀]
                      [SupercommutativeAlgebra R gr₀] (U₀ : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U₀] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr₀ U₀ F₀ →
                    ∀ [topR : TopologicalSpace R]
                      (opsR : LaurentConeBulkOperators R D d sourceGenerators.1
                        sourceGenerators.2.1 sourceGenerators.2.2.1 sourceGenerators.2.2.2),
                      LaurentConeBulkCoordinatesOn du laur D degD wtD d data R topR
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1
                        sourceGenerators.2.2.2 →
                    ∀ (ψX : IX → K → R) (ψZ : Fin (r - 1) → IZ → K → R),
                      finiteSliceMasterColumns X I r hr codimension g h bX bZ bXt degree P R gr₀ U₀ F₀
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1
                        sourceGenerators.2.2.2 d opsR
                        (productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm) ψX ψZ →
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
                      ∀ [TopologicalSpace Rτ]
                        (opsτ : LaurentConeBulkOperators Rτ D dτ targetGenerators.1
                          targetGenerators.2.1 targetGenerators.2.2.1 targetGenerators.2.2.2)
                        (uSeriesX : IX → VSeries) (uSeriesZ : Fin (r - 1) → IZ → VSeries)
                        (tX : IX → Rτ) (tZ : Fin (r - 1) → IZ → Rτ),
                        (∀ i, NovikovSuperSubstitution parity energy V (mirror.2.1 i)
                          (uSeriesX i)) →
                        (∀ j i, NovikovSuperSubstitution parity energy V (mirror.2.2 j i)
                          (uSeriesZ j i)) →
                        (∀ i, tX i ∈ Aτ ∧ hasSeries (uSeriesX i) (tX i)) →
                        (∀ j i, tZ j i ∈ Aτ ∧ hasSeries (uSeriesZ j i) (tZ j i)) →
                        finiteSlicePresentedAlong (fun _ _ e => (eqToIso e).toAlgEquiv)
                          (fun b v ψ B C D E _ _ => finiteSliceHorizontal b v ψ B C D E)
                          X I r hr codimension g h bX bZ
                          τIndex dτ ω bXt Rτ targetGenerators.1 targetGenerators.2.1
                          targetGenerators.2.2.1 targetGenerators.2.2.2 opsτ
                          (fun i k => σ (ψX i k))
                          (fun j i k => σ (ψZ j i k))
                          tX tZ := by
  refine @fun X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N i₃ i₄ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ
      V hV0 hVT hTV
      gr₀ j₁ j₂ U₀ j₃ F₀ hract topR opsR hrcoord ψX ψZ hcols v σ hv hσsc hσβ hσb hσtr
      topRτ opsτ uSeriesX uSeriesZ tX tZ hsubstX hsubstZ htX htZ => ?_
  apply (finiteSlicePresentedAlong_iff ..).2
  refine @fun g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade pXt pX pZ m
      hcont hz𝔸 ha𝔸 hQ𝔸 hb𝔸 hbulk𝔸 hcurve𝔸 hpar𝔸 hrefl𝔸 hzE𝔸 hcoordXt hcoordX hcoordZ => ?_
  have hdu : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by
    split_ifs <;> decide
  have hρ : ∀ x, (eqToIso m).toAlgEquiv.symm (σ x) =
      ((eqToIso m).toAlgEquiv.symm.toAlgHom.comp σ) x := fun _ => rfl
  with_reducible_and_instances
    have hT := @finiteSlice_transfer_apply X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N i₃ i₄ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ
      V hV0 hVT hTV
      v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hract
      topR opsR hrcoord topRτ opsτ g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade pXt pX pZ m
      hcont hz𝔸 ha𝔸 hQ𝔸 hb𝔸 hbulk𝔸 hcurve𝔸 hpar𝔸 hrefl𝔸 hzE𝔸
    revert hT
    rintro ⟨supp, hB, hC, hfil, hpU, hpa, hz⟩
    have hX := @finiteSlice_source_data X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N i₃ i₄ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ
      V hV0 hVT hTV
      v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hract
      g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      pX m uSeriesX tX hsubstX htX hcoordX
    have hXt := @finiteSlice_blowup_data X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N i₃ i₄ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ
      V hV0 hVT hTV
      v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hract
      g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      pXt m (hcoordXt.trans (Finset.sum_congr rfl fun k _ => congrArg _
        ((AlgEquiv.eq_symm_apply _).2 (hb𝔸 (τIndex k)))))
    have hZ := fun j => @finiteSlice_center_data X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N i₃ i₄ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex hmono dτ hdτ wtD data hdata wtDτ dataτ hdataτ
      V hV0 hVT hTV
      v σ hv hσsc hσβ hσb hσtr gr₀ j₁ j₂ U₀ j₃ F₀ hract
      g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
      j (pZ j) m (uSeriesZ j) (tZ j) (hsubstZ j) (htZ j) (hcoordZ j)
    have hnt := finiteSlice_completed_nontrivial (blowupLaurent ℂ (r : ℤ)) dataτ _ m
    exact @finiteSlice_horizontal_of_data X I i₁ i₂ r hr codimension g h ιX ιZ bX bZ i₃ i₄ _ instK bXt N degree
      P τIndex dτ ω _ topR gr₀ j₁ j₂ U₀ j₃ F₀ _ _ _ _ _ opsR
      (productCoeffLinear (blowupLaurent ℂ (r : ℤ)) data AlgEquiv.refl (fun β => β.val) enum.symm)
      (finiteSlice_curve_determined hdu (blowupLaurent ℂ (r : ℤ)) data enum)
      ψX ψZ hcols g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr k₁ k₂ 𝒜 k₃ Fil
      AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops𝔸 hbgrade pXt pX pZ
      hnt _ supp hB hC hfil hpU hpa hz hX hXt hZ _ _
      (fun i k => hρ (ψX i k)) (fun j i k => hρ (ψZ j i k))

end HodgeAtoms
