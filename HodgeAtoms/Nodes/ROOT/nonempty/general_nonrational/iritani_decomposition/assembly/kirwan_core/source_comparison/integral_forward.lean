module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.center_fourier_connection_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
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


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.forward_blocks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.coefficient_value.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.plus_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.int_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.order_ideals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.ring_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.coefficient_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.chamber_laurent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.column_matrices

/-!
The comparison of the three Fourier targets on the geometric columns, over the completed ring with an
integral energy.
-/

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

/-- The integral geometric matrices and the forward comparison for their graded quotient. -/
theorem exists_integral_forwardComparison :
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
    ∀ sub, sub = blowupSubstitutionCoordinates NX
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) →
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
    ∀ (φX : IX → HX) (φZ : IZ → HZ) (columnDegree : K → ℕ) (column : K → H) (basisDegree : K → ℤ)
      (basisParity : K → ZMod 2),
      (∀ i, φX i = DirectSum.of _ i.1 (bX i.1 i.2)) →
      (∀ i, φZ i = DirectSum.of _ i.1 (bZ i.1 i.2)) →
      (∀ i, columnDegree (.inl i) = i.1) →
      (∀ l i, columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
      (∀ i, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ l i, column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
      (∀ i, basisDegree (.inl i) = i.1) →
      (∀ l i, basisDegree (.inr (l, i)) = i.1) →
      (∀ i, basisParity i = basisDegree i) →
    let stride : ℤ := if Even (r : ℤ) then 1 else 2
    let s : ℤ := stride * ((r : ℤ) - 1)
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
              ∀ exponent : Bulk → J →₀ ℕ,
              (∀ ν, exponent ν = ν.1.sum (fun n m => Finsupp.single (enumeration n.val) m) +
                  ∑ n ∈ ν.2, Finsupp.single (enumeration n.val) 1) →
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
                let b𝓡 := Pi.basisFun 𝓡 K
                let grSource (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) (w : ℤ × ZMod 2) :=
                  (Submodule.pi Set.univ (fun i : K =>
                    grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i))).toAddSubgroup
                let grTarget (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) (w : ℤ × ZMod 2) :=
                  (Submodule.pi Set.univ (fun i : K =>
                    grading (w.1 - (basisDegree i + i.elim (fun _ => 0) (fun _ => (r : ℤ))),
                      w.2 - basisParity i))).toAddSubgroup
                let leftValue (v : K → 𝓡) β ν z k : HT :=
                  enumerationSign ν • (∑ i : K, coeff₀ z k (coeff β ν (v i)) • βT i)
                let root : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ)
                let point (inp : K) : (tower (columnDegree inp)).lim :=
                  embed (columnDegree inp) (word (columnDegree inp) ((column inp) (columnDegree inp)))
                ∃ (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) (_ : GradedRing grading)
                  (A Φ : Module.End 𝓡 (K → 𝓡)),
                  (∀ w x, x ∈ grading w ↔
                    ∀ β ν z k, coeff₀ z k (coeff β ν x) ≠ 0 →
                      curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧ bulkParity ν = w.2) ∧
                  (∀ inp i (β : QW) ν z k, coeff₀ z k (coeff β ν (A (b𝓡 inp) i)) =
                    enumerationSign ν • βT.repr ((if root ∣ k then (maps.blowup _ (point inp)).val
                      ((β.val.1, ![β.val.2 0, β.val.2 1 - k / root, k / root]), 0) (exponent ν) else 0).coeff z) i) ∧
                  (∀ inp (i : IX) (β : QW) ν z k, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inl i))) =
                    enumerationSign ν • (bX i.1).repr
                      (((maps.base _ (point inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) ∧
                  (∀ inp j (i : IZ) (β : QW) ν z k, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inr (j, i)))) =
                    enumerationSign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                      (((maps.center j _ (point inp)).val (β.val, k) (exponent ν)).coeff z) i.1) i.2) ∧
                  let Ψ := Φ * Ring.inverse A
                  IsUnit A ∧ IsUnit Φ ∧
                  LinearMap.IsHomogeneous Ψ (grSource grading) (grTarget grading) 0 ∧
                  (∀ (w : ℤ) (p : ZMod 2) (f out : K → 𝓡), f ∈ grSource grading (w, p) →
                    out ∈ grTarget grading (w, p) →
                    ∀ (vT : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J laurent laurentDegree weight w)
                      (vX : fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree weight w)
                      (vZ : Fin (r - 1) → fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J
                        laurent laurentDegree weight (w - r)),
                      (∀ β ν z k, (vT.val (β.val, k) (exponent ν)).coeff z = leftValue f β ν z k) →
                      (∀ β ν z k, (vX.val (β.val, k) (exponent ν)).coeff z =
                        enumerationSign ν • (∑ i : IX, coeff₀ z k (coeff β ν (out (.inl i))) • φX i)) →
                      (∀ j β ν z k, ((vZ j).val (β.val, k) (exponent ν)).coeff z =
                        enumerationSign ν • (∑ i : IZ, coeff₀ z k (coeff β ν (out (.inr (j, i)))) •
                          toCenter (φZ i))) →
                      (out = Ψ f → LaurentFourierComparison maps (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1))
                        {l | laurent l} laurentDegree weight w vT.val vX.val (fun j => (vZ j).val))) ∧
                  LinearMap.IsHomogeneous A (grSource grading) (grSource grading) 0 ∧
                  LinearMap.IsHomogeneous Φ (grSource grading) (grTarget grading) 0 := by
  intro X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ hUnitX hUnitZ N F H J NX Λ lat QW sub₁ hsub
    curveDegree Xt cn HX HZ HT HC inclZ restrictZ toCenter c IX IZ K φX₁ φZ₁ columnDegree₁ column₁
    basisDegree₁ basisParity₁ hφX hφZ hcdl hcdr hcoll hcolr hbdl hbdr hbp
    stride s du ζ a laur R₀ coeff₀ monomial₀
  have H0 := @iritaniForwardFourierBlocks X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ
    hUnitX hUnitZ N
  extract_lets -descend at H0
  rename_i sub φX φZ columnDegree column basisDegree basisParity sourceScale targetScale
  have e1 : sub₁ = sub := hsub
  have e2 : φX₁ = φX := funext fun i => (hφX i).trans (by first | rfl | congr!)
  have e3 : φZ₁ = φZ := funext fun i => (hφZ i).trans (by first | rfl | congr!)
  have e4 : columnDegree₁ = columnDegree := funext fun x => by
    rcases x with x | ⟨l, x⟩
    · exact hcdl x
    · exact hcdr l x
  have e5 : column₁ = column := funext fun x => by
    rcases x with x | ⟨l, x⟩
    · exact (hcoll x).trans (by first | rfl | (dsimp only [column]; congr!))
    · exact (hcolr l x).trans (by first | rfl | (dsimp only [column]; congr!))
  have e6 : basisDegree₁ = basisDegree := funext fun x => by
    rcases x with x | ⟨l, x⟩
    · exact hbdl x
    · exact hbdr l x
  have e7 : basisParity₁ = basisParity := funext fun x => (hbp x).trans (congrArg (fun f : K → ℤ => (f x : ZMod 2)) e6)
  subst e1 e2 e3 e4 e5 e6 e7
  intro frame one hone weight P hP chamber laurent chamberDegree laurentDegree G tower embed
    maps hmaps word hword enumeration d EvenIndex OddIndex Bulk exponent₁ hexp
  have H1 := H0 frame one hone
  extract_lets -descend at H1
  have H2 := H1 P hP
  extract_lets -descend at H2
  have H3 := H2 maps hmaps word hword enumeration
  extract_lets -descend +onlyGivenNames exponent at H3
  have e10 : exponent₁ = exponent := funext fun ν => (hexp ν).trans (by first | rfl | congr!)
  subst e10
  intro enumerationSign bulkOrder
    bulkDegree bulkParity βT hβT ample hample energy henergy henergy0 henergyfin energyReal
    SuperPoly CurvePoly Raw data 𝓡 coeff b𝓡 grSource grTarget leftValue root point
  extract_lets -descend at H3
  have H4 := H3 βT hβT ample hample energy henergy henergy0 henergyfin
  extract_lets -descend at H4
  have hdu : du < 0 := exceptionalVariableDegree_neg (r : ℤ)
  have hrpos : ∀ β : QW, β ≠ 0 → 0 < energyReal β := fun β hβ => Nat.cast_pos.mpr (henergy0 β hβ)
  have hrfin : ∀ c : ℝ, {β : QW | energyReal β < c}.Finite := fun c =>
    (henergyfin ⌈c⌉₊).subset fun β (hβ : (energy β : ℝ) < c) =>
      Nat.cast_lt.mp (hβ.trans_le (Nat.le_ceil c))
  refine (exists_blowupLaurent_plusRing (r : ℤ)).elim fun Rplus h1 => h1.elim fun scalarplus h1 =>
    h1.elim fun Jplus h1 => ?_
  have g0 := exists_coneBulk_intGrading (degM := curveDegree) (d := d) (by exact hdu) laur hrpos hrfin
  extract_lets -descend at g0
  have g1 := g0 data
  extract_lets -descend at g1
  refine g1.elim fun grading h2 => h2.elim fun instG hgrading => ?_
  have i1 := exists_coneBulk_orderIdeals data energy henergyfin
  extract_lets -descend at i1
  refine i1.elim fun Ipos hIpos => ?_
  have s1 := exists_coneBulk_scalarMap data
  extract_lets -descend at s1
  refine s1.elim fun σ hσ => ?_
  have p1 := exists_coneBulk_constantTermMap data hrpos
  extract_lets -descend at p1
  refine p1.elim fun π hπ => ?_
  have hs0 : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ≠ 0 :=
    ramificationIndex_ne_zero (r : ℤ) (by exact_mod_cast hr)
  have hθ : ∀ n, weight (enumeration n) = 2 - (d n : ℤ) := by
    intro n
    change (2 - (frame.degree (enumeration n).1 : ℤ) - 2 * (enumeration n).2 : ℤ) =
      2 - ((frame.degree (enumeration n).1 + 2 * (enumeration n).2 : ℕ) : ℤ)
    push_cast
    ring
  refine (exists_directSum_basis bX).elim fun BX hBX => ?_
  refine (exists_center_basis X I r hr codimension bZ).elim fun BC hBC => ?_
  have m0 := exists_fourierMatrices_of_columns (by exact hdu) laur
    (M := QW) (degM := curveDegree) (wt := energyReal) (d := d) hrfin
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr)) hs0 (fun x => x ∈ lat.2.1.2.2) (fun x => x ∈ QW)
    (blowupSubstitution_mem_of_mem_chamber (X := X.over) I r hr codimension _ g _)
    (fun x hx => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hx)
    (fun x => lat.1.2.2.2 x) (weight_blowupSubstitution X I r hr codimension g) weight
    (Subtype.val : QW → Λ) (fun β => β.2) (fun _ => rfl) enumeration hθ
    exponent (fun _ => by first | rfl | congr!) enumerationSign (fun _ => by first | rfl | congr!)
    βT columnDegree (fun i => ⟨_, hβT i⟩) BX (fun i => i.1) (fun i => ⟨_, hBX.1 i⟩)
    BC (fun i => i.1)
    (fun i => ⟨_, (hBC.1 i).trans (masterBorelSupportGysin_ordinaryCohomologyPullback_of _ _ _)⟩)
    φX hBX.1 (fun i => toCenter (φZ i)) hBC.1
    (fun y i => (bX i.1).repr (y i.1) i.2) hBX.2
    (fun y i => (bZ i.1).repr
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y i.1) i.2) hBC.2
    (fun inp => columnDegree inp) (fun inp => columnDegree inp - r)
    (fun inp => maps.blowup _ (point inp)) (fun inp => maps.base _ (point inp))
    (fun inp j => maps.center j _ (point inp))
  extract_lets -descend at m0
  have m1 := m0 data
  extract_lets -descend at m1
  refine m1.elim fun A h4 => h4.elim fun Φ h4 => ?_
  have hσ' : ∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = (0, ∅) then x else 0 := by
    intro β ν x
    with_reducible refine (hσ β ν x).trans ?_
    exact congrArg (fun i => @ite _ _ i x 0) (Subsingleton.elim _ _)
  have H5 := H4 Rplus (by with_reducible exact h1.1) scalarplus (by with_reducible exact h1.2.1)
    σ π (by with_reducible exact hσ') (by with_reducible exact hπ) Jplus Ipos
    (by with_reducible exact h1.2.2) (by with_reducible exact hIpos) grading
    (by with_reducible exact hgrading)
  have H6 := H5 A Φ (by with_reducible exact h4.2.2.2.1) (by with_reducible exact h4.2.2.2.2.1)
    (by with_reducible exact h4.2.2.2.2.2)
  refine ⟨grading, instG, A, Φ, hgrading, h4.1, h4.2.1, h4.2.2.1, ?_⟩
  intro Ψ
  refine ⟨H6.1, H6.2.1, ?_, ?_, H6.2.2.1, ?_⟩
  · refine LinearMap.isHomogeneous_def.mpr fun p x hx i hi => ?_
    have h9 := H6.2.2.2.2.1.map_mem hx i hi
    rcases i with i | i
    · exact h9
    · exact h9
  · intro w p f out hf hout vT vX vZ hvT hvX hvZ
    refine H6.2.2.2.2.2 w p f out hf (fun i hi => ?_) vT vX vZ hvT hvX hvZ
    have h9 := hout i hi
    rcases i with i | i
    · exact h9
    · exact h9
  · refine LinearMap.isHomogeneous_def.mpr fun p x hx i hi => ?_
    have hΦ := H6.2.2.2.1.map_mem hx i hi
    rcases i with i | i
    · exact hΦ
    · exact hΦ

end HodgeAtoms
