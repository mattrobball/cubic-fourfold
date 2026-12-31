module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_inverse_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_linear_combination_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

public noncomputable section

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

attribute [local irreducible] degreewiseBulkCoordinateCompletion

set_option profiler true in
/-- The actual Laurent Fourier comparison `Ψ̄ = ΦA⁻¹` and its inverse admit restriction
along the formal inverse of the normalized blowup mirror map.

The graph of the comparison is read on the blowup Kirwan basis using
`LaurentFourierComparison` and the completed geometric Fourier projections.
The master coordinates are sent to the finite-slice linear combinations of
the coordinates of `V`. The images of both comparison matrices have support
in the finite-coordinate part `A(τ̃)` of the graded Laurent completion. Exponents of
`V` in the common root are rescaled to the ramified Laurent variable. The quotient
projection condition expresses continuity for the cone-bulk filtration. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1"]
theorem restrictedIsometryChild1 :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    letI : IsIntegral X.over.left := X.isIntegral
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
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let column : K → H
      | .inl i => DirectSum.of _ i.1 (c.1 i.1 i.2)
      | .inr ⟨q, (l, i)⟩ => DirectSum.of _ (2 * l.val + q + 2) (c.2.1 q l i)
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
              let source := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d
              let target := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dτ
              let data := source.2.2.2
              let dataτ := target.2.2.2
              let R := coneBulkCompletedAlgebra data
              let Rτ := coneBulkCompletedAlgebra dataτ
              let Aτ := finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
              let B := Pi.basisFun R K
              let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
              let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
              let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
              let exponent (ν : Bulk) : J →₀ ℕ :=
                ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1
              let sign (ν : Bulk) : ℤ :=
                let word := (ν.2.sort).map (fun n => enum n.val)
                bulkKoszulSign (bulk degree) word.get
              let coeff (x : R) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) : ℂ :=
                laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
              let energy := masterEffectiveEnergy X.over I r hr codimension g
                (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
              let VSeries := TauCeti.NovikovSeries
                (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
                D energy
              let T := (finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
                b one degree hb1 hbdeg P hP bXt ω).1
              let generator (i : K) : VSeries :=
                TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
              ∀ (V : K → VSeries),
                (∀ i k, (((V i).coeff 0).coeff 0).coeff k = 0) →
                (∀ i, NovikovSuperSubstitution parity energy V (T i) (generator i)) →
                (∀ i, NovikovSuperSubstitution parity energy T (V i) (generator i)) →
                let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
                let laurent (l : Λ × ℤ) := l.1 ∈ D
                let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
                let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
                let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
                ∀ (maps : FourierProjectionMaps G
                  (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (bulk degree))
                  (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (bulk degree)) r),
                  CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
                  ∀ (Ψ : (K → R) ≃ₗ[R] (K → R)),
                    (∀ inp : K,
                      ∃ (vT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT)
                        (vX : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX)
                        (vZ : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC),
                        let f := B inp
                        let out := Ψ f
                        (∀ (β : D) ν z k, (vT (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : K, coeff (f i) β ν z k • bXt i) ∧
                        (∀ (β : D) ν z k, (vX (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : IX, coeff (out (.inl i)) β ν z k • φX i) ∧
                        (∀ j (β : D) ν z k, (vZ j (β.val, k) (exponent ν)).coeff z =
                          sign ν • ∑ i : IZ, coeff (out (.inr ⟨i.1, (j, i.2)⟩)) β ν z k • φZ i) ∧
                        LaurentFourierComparison maps
                          (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1)) {l | laurent l}
                          laurentDegree (bulk degree) (columnDegree inp) vT vX vZ) →
                    let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
                      hUnitX hUnitZ N b
                    let sourceGenerators := laurentConeBulkGenerators du laur source.1
                      source.2.1 source.2.2.1 d data
                    let targetGenerators := laurentConeBulkGenerators du laur target.1
                      target.2.1 target.2.2.1 dτ dataτ
                    ∃ (v : K → {x : Rτ // x ∈ Aτ}) (σ : R →ₐ[ℂ] Rτ),
                      (∀ i (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
                        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
                        let n' := Finsupp.mapDomain τIndex n
                        laur.presentation.coefficient z k
                          (coneBulkCoefficient dataτ β
                            (n'.subtypeDomain (fun j => Even (dτ j)),
                              n'.support.subtype (fun j => Odd (dτ j))) (v i).val) =
                          if z = 0 ∧ stride ∣ k then
                            (((V i).coeff β).coeff n).coeff (k / stride) else 0) ∧
                      (∀ x, σ (laurentConeBulkScalar du laur source.1
                        source.2.1 source.2.2.1 d data x) =
                        laurentConeBulkScalar du laur target.1 target.2.1 target.2.2.1 dτ dataτ x) ∧
                      (∀ β : D, σ (sourceGenerators.2.2.1 β) = targetGenerators.2.2.1 β) ∧
                      (∀ a, σ (sourceGenerators.2.2.2 a) =
                        ∑ i : K, coords i (enum a) • (v i).val) ∧
                      (∀ n, ∃ m, ∀ x : R,
                        ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) ∧
                      (∀ x, σ x ∈ Aτ) ∧
                      ∀ i j : K, σ (Ψ (B j) i) ∈ Aτ ∧ σ (Ψ.symm (B j) i) ∈ Aτ := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
  intro F A H J bulk NX Λ lat D Ct s sub stride du laur
  intro IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c columnDegree column parity
  intro b one degree hb1 hbdeg P hP bXt hbXt ω enum τIndex _ dτ hτ
  intro d source target data dataτ R Rτ Aτ B EvenIndex OddIndex Bulk exponent sign coeff
  intro energy VSeries T generator V hzero hTV hVT
  intro chamber laurent chamberDegree laurentDegree G maps _ Ψ _ coords sourceGenerators targetGenerators
  letI : IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hw := blowupTargetCompletion_weight_bounds ℂ X.over I r hr codimension _ g ω dτ
  have hc := finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b degree hbdeg
  have hv := finiteSliceInverseWeights X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP bXt hbXt ω V hzero hTV hVT
  have hdu : du ≠ 0 := by
    dsimp only [du]
    split <;> norm_num
  -- State the substitution over the target curve monoid, degree and weight; the source
  -- completion has the same ones (definitionally). The coefficient clause then matches
  -- up to `convert`, and the source generators are identified by `hgen`.
  have hsub := finiteBulkLinearCombinationSubstitution du laur target.1 target.2.1 target.2.2.1
    hw.1 hw.2 d dτ data dataτ K columnDegree τIndex hτ J enum coords
    (fun i a => hc i (enum a)) hdu stride
    (fun i β n k => (((V i).coeff β).coeff n).coeff k) hzero hv
  have restrictBoth (σ : R →ₐ[ℂ] Rτ) (hs : ∀ x : R, σ x ∈ Aτ) :
      ∀ i j : K, σ (Ψ (B j) i) ∈ Aτ ∧ σ (Ψ.symm (B j) i) ∈ Aτ :=
    fun i j => ⟨hs (Ψ (B j) i), hs (Ψ.symm (B j) i)⟩
  have hgen : sourceGenerators =
      laurentConeBulkGenerators du laur target.1 target.2.1 target.2.2.1 d data := rfl
  obtain ⟨v, σ, h1, h2, h3, h4, h5, h6⟩ := hsub
  refine ⟨v, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i β n z k hn n'
    convert h1 i β n z k hn using 3
  · apply h2
  · intro β
    exact (congrArg (fun g => σ (g.2.2.1 β)) hgen).trans (h3 β)
  · intro a
    exact (congrArg (fun g => σ (g.2.2.2 a)) hgen).trans (h4 a)
  · assumption
  · exact h6
  · exact restrictBoth σ h6

end HodgeAtoms
