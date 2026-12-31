module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
public import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.forward_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.projection_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.class_zero_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.blowup_initial_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.unit_of_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.positive_block
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.lattice
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.initial_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.projection_matrix_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_matrix_block

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option tactic.hygienic false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- Invertibility and grading of the two Fourier blocks, and the forward
comparison for the quotient acting on homogeneous columns. -/
theorem iritaniForwardFourierBlocks :
    ∀
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    [Fintype (Σ d, ιX d)] [Fintype (Σ d, ιZ d)]
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ},
    letI : IsProjective (W[X.over,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let sub := blowupSubstitutionCoordinates NX (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    let curveDegree : QW →+ ℤ := lat.1.2.2.2.comp QW.subtype
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let inclZ : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
    let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
    let toCenter : HZ →ₐ[ℂ] HC :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let K := IX ⊕ (Fin (r - 1) × IZ)
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr (l, i) => 2 * l.val + i.1 + 2
    let column : K → H
      | .inl i => DirectSum.of _ i.1 (c.1 i.1 i.2)
      | .inr (l, i) => DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)
    let basisDegree : K → ℤ
      | .inl i => i.1
      | .inr (_, i) => i.1
    let basisParity (i : K) : ZMod 2 := basisDegree i
    let stride : ℤ := if Even (r : ℤ) then 1 else 2
    let _s : ℤ := stride * ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1))
    let a (l : Fin (r - 1)) : ℂ := (-1) ^ l.val *
      Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1))
    let laur := blowupLaurent ℂ (r : ℤ)
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R₀ := laur.carrier
    let coeff₀ := laur.presentation.coefficient
    let monomial₀ (v : ℂ) (k : ℤ) : R₀ :=
      laur.presentation.polynomialMap (LaurentPolynomial.C (Polynomial.C v) * LaurentPolynomial.T k)
    let sourceScale : K → R₀
      | .inl _ => 1
      | .inr (l, _) => monomial₀ (a l) (stride * (l.val + 1))
    let targetScale : K → R₀
      | .inl _ => 1
      | .inr (j, _) => monomial₀ ((qAmplitude r : ℂ) * qPhase r j.val) (centerAmplitudePower r hr)
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      let weight (j : J) : ℤ := 2 - (frame.degree j.1 : ℤ) - 2 * j.2
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g weight),
        GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P →
        let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
        let laurent (l : Λ × ℤ) := l.1 ∈ QW
        let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
        let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
        let G := masterFourierSourceFiltration X I r hr codimension g ω N frame.basis frame.degree
        let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
          TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        let embed (w : ℤ) : G.1 w →ₗ[ℂ] (tower w).lim :=
          TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
        ∀ (maps : FourierProjectionMaps G
          (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree weight)
          (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree weight)
          (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree weight) r),
          CompletedFourierProjections X I r hr codimension g ω h N frame.basis frame.degree P maps →
          ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
            (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
              let p (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
                if β = 0 ∧ ν = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ω N frame.basis frame.degree d p R ∧
                (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) →
            ∀ (enumeration : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ :=
                frame.degree (enumeration n).1 + 2 * (enumeration n).2
              let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
              let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
              let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
              let exponent (ν : Bulk) : J →₀ ℕ :=
                ν.1.sum (fun n m => Finsupp.single (enumeration n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enumeration n.val) 1
              let enumerationSign (ν : Bulk) : ℤ :=
                let word := (ν.2.sort).map (fun n => enumeration n.val)
                bulkKoszulSign weight word.get
              let bulkOrder (ν : Bulk) : ℕ :=
                ν.1.sum (fun n m => n.val.val * m) + ∑ n ∈ ν.2, n.val.val
              let bulkDegree (ν : Bulk) : ℤ :=
                ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
                  ∑ n ∈ ν.2, (2 - (d n.val : ℤ))
              let bulkParity (ν : Bulk) : ZMod 2 := ν.2.card
              ∀ (βT : Module.Basis K ℂ HT),
                (∀ i, βT i = DirectSum.of _ (columnDegree i)
                  (ConcreteCategory.hom (kirwanMapXTilde h (columnDegree i))
                    ((column i) (columnDegree i)))) →
              ∀ (ample : InvertibleSheaf (W[X.over,I]).left),
                IsAmple (W[X.over,I]).left ample →
              ∀ (energy : QW →+ ℕ),
                (∀ (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (curve : QW),
                  curve.val = lat.1.2.1 (masterBlowupCurveEquiv X.over I β.val) →
                  (energy curve : ℝ) = energyOnEffectiveNumericalClasses (W[X.over,I]).hom ample β) →
                (∀ β, β ≠ 0 → 0 < energy β) →
                (∀ b : ℕ, {β : QW | energy β < b}.Finite) →
                let energyReal : QW →+ ℝ := (Nat.castAddMonoidHom ℝ).comp energy
                let SuperPoly := MvPolynomial EvenIndex ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIndex →₀ ℂ)
                let CurvePoly := R₀ ⊗[ℂ] AddMonoidAlgebra ℂ QW
                let Raw := CurvePoly ⊗[ℂ] SuperPoly
                letI : Ring SuperPoly := Algebra.TensorProduct.instRing
                letI : Algebra ℂ SuperPoly := Algebra.TensorProduct.instAlgebra
                letI : Ring CurvePoly := Algebra.TensorProduct.instRing
                letI : Algebra ℂ CurvePoly := Algebra.TensorProduct.instAlgebra
                letI : Ring Raw := Algebra.TensorProduct.instRing
                letI : Algebra ℂ Raw := Algebra.TensorProduct.instAlgebra
                let data := coneBulkGradedCompletion ℂ R₀ laur.grading
                  laur.presentation.isInternal laur.presentation.one_mem laur.presentation.mul_mem
                  QW curveDegree energyReal (fun β => Nat.cast_nonneg (energy β)) d
                let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
                let coeff := coneBulkCoefficient data
                ∀ (Rplus : Subring R₀),
                  (∀ x : R₀, x ∈ Rplus ↔ x ∈ laurentOrderFiltration laur 0) →
                  ∀ (scalarplus : ℂ →+* Rplus),
                    Rplus.subtype.comp scalarplus = algebraMap ℂ R₀ →
                    ∀ (σ : R₀ →+* 𝓡) (π : 𝓡 →+* R₀),
                      (∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = (0, ∅) then x else 0) →
                      (∀ x, π x = coeff 0 (0, ∅) x) →
                      ∀ (Jplus : ℕ → Ideal Rplus) (Ipos : ℕ → Ideal 𝓡),
                        (∀ p x, x ∈ Jplus p ↔ ∀ z k, k < (p : ℤ) → coeff₀ z k x.val = 0) →
                        (∀ p x, x ∈ Ipos p ↔
                          ∀ β ν, energy β + bulkOrder ν < p → coeff β ν x = 0) →
                        ∀ (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) [GradedRing grading],
                          (∀ w x, x ∈ grading w ↔
                            ∀ β ν z k, coeff₀ z k (coeff β ν x) ≠ 0 →
                              curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧
                                bulkParity ν = w.2) →
                          let P𝓡 := K → 𝓡
                          let bplus := Pi.basisFun Rplus K
                          let b𝓡 := Pi.basisFun 𝓡 K
                          let grSource (w : ℤ × ZMod 2) :=
                            (Submodule.pi Set.univ (fun i : K =>
                              grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i))).toAddSubgroup
                          let grTarget (w : ℤ × ZMod 2) :=
                            (Submodule.pi Set.univ (fun i : K =>
                              grading (w.1 - (basisDegree i + (match i with
                                | .inl _ => 0 | .inr _ => (r : ℤ))),
                                w.2 - basisParity i))).toAddSubgroup
                          let D (z : IZ) (x : IX) : ℂ :=
                            (bZ z.1).repr ((restrictZ (φX x)) z.1) z.2
                          let leading (out inp : K) : Rplus :=
                            match out, inp with
                            | .inl x, .inl y => if x = y then 1 else 0
                            | .inl _, .inr _ => 0
                            | .inr (_, z), .inl x => scalarplus (D z x)
                            | .inr (j, z), .inr (l, m) =>
                                if z = m then scalarplus ((ζ ^ (j.val * (l.val + 1)))⁻¹) else 0
                          let _L : Module.End Rplus (K → Rplus) := bplus.constr Rplus (fun j i => leading i j)
                          let leftValue (v : P𝓡) β ν z k : HT :=
                            enumerationSign ν •
                              (∑ i : K, coeff₀ z k (coeff β ν (v i)) • βT i)
                          ∀ (A Φ : Module.End 𝓡 P𝓡),
                            (∀ inp, ∀ aT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT,
                              let w : ℤ := columnDegree inp
                              let v := (column inp) (columnDegree inp)
                              let t := embed w (word (columnDegree inp) v)
                              FourierCoefficientReindex (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1))
                                (maps.blowup w t).val aT →
                              ∀ β ν z k, (aT (β.val, k) (exponent ν)).coeff z =
                                leftValue (A (b𝓡 inp)) β ν z k) →
                            (∀ inp β ν z k,
                              let w : ℤ := columnDegree inp
                              let v := (column inp) (columnDegree inp)
                              let t := embed w (word (columnDegree inp) v)
                              ((maps.base w t).val (β.val, k) (exponent ν)).coeff z =
                                enumerationSign ν •
                                  (∑ i : IX, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inl i))) • φX i)) →
                            (∀ inp j β ν z k,
                              let w : ℤ := columnDegree inp
                              let v := (column inp) (columnDegree inp)
                              let t := embed w (word (columnDegree inp) v)
                              ((maps.center j w t).val (β.val, k) (exponent ν)).coeff z =
                                enumerationSign ν •
                                  (∑ i : IZ, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inr (j, i)))) •
                                    toCenter (φZ i))) →
                              let Ψ := Φ * Ring.inverse A
                              IsUnit A ∧ IsUnit Φ ∧
                              LinearMap.IsHomogeneous A grSource grSource 0 ∧
                              LinearMap.IsHomogeneous Φ grSource grTarget 0 ∧
                              LinearMap.IsHomogeneous Ψ grSource grTarget 0 ∧
                              (∀ (w : ℤ) (p : ZMod 2) (f out : P𝓡), f ∈ grSource (w, p) →
                                out ∈ grTarget (w, p) →
                                ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J
                                    laurent laurentDegree weight w)
                                  (vX : fourierTargetPositivePiece (ComplexPoint X.over) Λ J
                                    laurent laurentDegree weight w)
                                  (vZ : Fin (r - 1) → fourierTargetPositivePiece
                                    (ComplexPoint cn.1.over) Λ J laurent laurentDegree weight
                                    (w - r)),
                                  (∀ β ν z k, (vT.val (β.val, k) (exponent ν)).coeff z =
                                    leftValue f β ν z k) →
                                  (∀ β ν z k, (vX.val (β.val, k) (exponent ν)).coeff z =
                                    enumerationSign ν • (∑ i : IX,
                                      coeff₀ z k (coeff β ν (out (.inl i))) • φX i)) →
                                  (∀ j β ν z k, ((vZ j).val (β.val, k) (exponent ν)).coeff z =
                                    enumerationSign ν • (∑ i : IZ,
                                      coeff₀ z k (coeff β ν (out (.inr (j, i)))) •
                                        toCenter (φZ i))) →
                                  (out = Ψ f → LaurentFourierComparison maps
                                    (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1))
                                    {l | laurent l} laurentDegree weight w vT.val vX.val
                                    (fun j => (vZ j).val))) := by
  intro X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ hUnitX hUnitZ N F H J NX Λ lat QW sub
    curveDegree Xt cn HX HZ HT HC inclZ restrictZ toCenter c IX IZ K φX φZ columnDegree column
    basisDegree basisParity stride s du ζ a laur R₀ coeff₀ monomial₀ sourceScale targetScale
    frame one hone weight P hP chamber laurent chamberDegree laurentDegree G tower embed
    maps hmaps word hword enumeration d EvenIndex OddIndex Bulk exponent enumerationSign bulkOrder
    bulkDegree bulkParity βT hβT ample hample energy henergy henergy0 henergyfin energyReal
    SuperPoly CurvePoly Raw data 𝓡 coeff Rplus hRplus scalarplus hscalarplus σ π hσ hπ
    Jplus Ipos hJplus hIpos grading instG hgrading P𝓡 bplus b𝓡 grSource grTarget
    Dm leading L leftValue A Φ hA hΦX hΦZ Ψ
  have hgrSource : DirectSum.Decomposition grSource :=
    piGradedDecomposition grading (fun k => (columnDegree k, basisParity k))
  let shiftT : K → ℤ := fun k => match k with | .inl _ => 0 | .inr _ => (r : ℤ)
  have hTgt : grTarget = fun w => (Submodule.pi Set.univ (fun i : K =>
      grading (w.1 - (basisDegree i + shiftT i), w.2 - basisParity i))).toAddSubgroup := by
    funext w
    refine congrArg Submodule.toAddSubgroup (congrArg (Submodule.pi Set.univ) (funext fun i => ?_))
    rcases i with i | i <;> rfl
  have hgrTarget : DirectSum.Decomposition grTarget := by
    rw [hTgt]
    exact piGradedDecomposition grading (fun k => (basisDegree k + shiftT k, basisParity k))
  have hdu : du < 0 := exceptionalVariableDegree_neg (r : ℤ)
  have hs0 : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ≠ 0 :=
    ramificationIndex_ne_zero (r : ℤ) (by exact_mod_cast hr)
  have hsubmem : ∀ l ∈ lat.2.1.2.2, sub.1 l ∈ QW :=
    blowupSubstitution_mem_of_mem_chamber (X := X.over) I r hr codimension _ g _
  have hθ : ∀ n, weight (enumeration n) = 2 - (d n : ℤ) := by
    intro n
    change (2 - (frame.degree (enumeration n).1 : ℤ) - 2 * (enumeration n).2 : ℤ) =
      2 - ((frame.degree (enumeration n).1 + 2 * (enumeration n).2 : ℕ) : ℤ)
    push_cast
    ring
  have hgT : ∀ w f, f ∈ grSource w ↔
      ∀ i, f i ∈ grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i) :=
    fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  have : Finset.HasAntidiagonal QW := (nonempty_hasAntidiagonal_of_energy energy henergyfin).some
  have hsep₀ : ∀ x : R₀, (∀ j k, coeff₀ j k x = 0) → x = 0 := fun x hx =>
    laurent_eq_of_coefficient laur x 0 fun z k => by rw [hx z k, map_zero]
  have hdeg₀ : ∀ {w : ℤ} {x : R₀}, x ∈ laur.grading w → ∀ j k,
      coeff₀ j k x ≠ 0 → 2 * (j : ℤ) + k * du = w :=
    fun {w x} hx j k hne => coeff_degree_gen laur.presentation coeff₀ rfl hx hne
  with_reducible_and_instances
    have hpos := positive_block data energy rfl coeff₀ du bulkDegree bulkParity (fun _ => rfl)
      hsep₀ hdeg₀ grading hgrading π hπ henergy0 bulkOrder
      (fun mb => (coneBulkOrder_def mb).symm) (fun β ν x => coeff β ν x)
      (fun _ _ _ => rfl) Ipos hIpos
  have hcompl := hpos.1
  have htwo := hpos.2.1
  have hker := hpos.2.2.2.2.2
  clear hpos
  with_reducible
    have hAblock := chamber_matrix_block X I r hr codimension g ω h bX bZ
      hUnitX hUnitZ columnDegree column basisParity (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) frame one hone P maps hmaps word hword enumeration βT
      hβT 𝓡 coeff π hπ Ipos grading hgrading hcompl htwo hker A
      hA
  have hHomA := hAblock.1
  have hUnitA := hAblock.2.1
  have hcne := hAblock.2.2.2
  clear hAblock
  have hLXX : ∀ x y : IX, L (bplus (.inl y)) (.inl x) = if x = y then 1 else 0 :=
    fun x y => congrFun (Module.Basis.constr_basis _ _ _ _) _
  have hLXZ : ∀ (x : IX) (m : Fin (r - 1) × IZ), L (bplus (.inr m)) (.inl x) = 0 :=
    fun x m => congrFun (Module.Basis.constr_basis _ _ _ _) _
  have hLZX : ∀ (j : Fin (r - 1)) (z : IZ) (x : IX),
      L (bplus (.inl x)) (.inr (j, z)) = scalarplus (Dm z x) :=
    fun j z x => congrFun (Module.Basis.constr_basis _ _ _ _) _
  have hLZZ : ∀ (j : Fin (r - 1)) (z : IZ) (l : Fin (r - 1)) (m : IZ),
      L (bplus (.inr (l, m))) (.inr (j, z)) =
        if z = m then scalarplus ((ζ ^ (j.val * (l.val + 1)))⁻¹) else 0 :=
    fun j z l m => congrFun (Module.Basis.constr_basis _ _ _ _) _
  with_reducible
    have hΦblock := projection_matrix_block X I r hr codimension g ω h bX bZ
      hUnitX hUnitZ columnDegree column basisDegree basisParity
      shiftT (fun _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) sourceScale targetScale (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) hcne frame one hone P hP maps hmaps word hword enumeration 𝓡 coeff Rplus hRplus scalarplus hscalarplus σ π hσ hπ Jplus Ipos hJplus
      grading hgrading hcompl htwo hker L hLXX hLXZ hLZX hLZZ
      (fun i j => match i, j with
        | .inl _, .inl _ => s
        | .inl _, .inr (l, _) => stride * ((r : ℤ) + l.val)
        | .inr _, _ => stride)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) Φ hΦX hΦZ
  have hHomΦ' := hΦblock.1
  have hUnitΦ := hΦblock.2.1
  clear hΦblock
  have hHomΦ : LinearMap.IsHomogeneous Φ grSource grTarget 0 := by
    rw [hTgt]
    with_reducible exact hHomΦ'
  have hHomΦinv : LinearMap.IsHomogeneous (Ring.inverse Φ) grTarget grSource 0 :=
    isHomogeneous_ringInverse_between hHomΦ hUnitΦ
  have hQuot := unit_quotient_facts hUnitA hUnitΦ hHomA hHomΦ hHomΦinv
  have hHomΨ := hQuot.2.2.2.1
  have hsuppL := laurentCoefficient_support du hdu laur
  have h1 := forward_comparison_of_graded_matrices data coeff₀ (laurentCoefficient_mul du laur)
    (fun x => (hsuppL x).1) (fun x => (hsuppL x).2)
    (𝓡 := 𝓡) (fun z k β ν x => coeff₀ z k (coeff β ν x)) rfl energy henergyfin (Subtype.val : QW → Λ)
    Subtype.val_injective (fun _ _ => rfl) enumeration weight hθ exponent (fun _ => rfl)
    enumerationSign (fun _ => rfl) lat.1.2.2.2 (fun _ => rfl) du hdu laurent
    (fun l => by simp [laurent]) laurentDegree (fun _ => rfl) (lat.2.1.2.2 : Set Λ) (fun l : Λ => (sub.1 l, sub.2 l))
    (blowupSubstitutionCoordinates_injective NX _ hs0)
    (fun x hx => ⟨⟨_, hsubmem x hx⟩, rfl⟩) chamberDegree chamber (fun _ => Iff.rfl)
    Xt X cn.1 maps grading
    (fun w x hx β ν z k hne => ((hgrading w x).1 hx β ν z k hne).1) βT columnDegree φX
    (fun i => toCenter (φZ i)) basisParity
    (fun inp => embed (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp))))
    (fun i => b𝓡 i) (fun _ => rfl) A Φ hUnitA hgT hHomA
  have hcmp := h1 hA hΦX hΦZ
  refine ⟨hUnitA, hUnitΦ, hHomA, hHomΦ, hHomΨ, ?_⟩
  intro w p f out hf _ vT vX vZ hvT hvX hvZ heq
  exact hcmp w f out (fun i => ⟨_, hf i (Set.mem_univ i)⟩) vT vX vZ hvT hvX hvZ heq

end HodgeAtoms
