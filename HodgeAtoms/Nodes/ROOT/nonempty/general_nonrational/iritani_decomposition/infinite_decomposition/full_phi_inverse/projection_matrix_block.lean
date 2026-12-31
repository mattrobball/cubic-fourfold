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
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.basis_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.word_exponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.positive_block
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.lattice
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.base_center_initial_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.initial_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.column_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing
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

/-- The matrix of the completed projections to the base and to the centers, on the geometric
columns: it is homogeneous of degree zero and invertible, its rescaled reduction at curve class zero
and bulk exponent zero has coefficients in the subring of nonnegative orders, and there it has the
exceptional leading block and the two stage inverse expansion. -/
theorem projection_matrix_block :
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
    let Λ := (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let curveDegree : QW →+ ℤ := lat.1.2.2.2.comp QW.subtype
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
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
    ∀ (columnDegree : K → ℕ) (column : K → H) (basisDegree : K → ℤ) (basisParity : K → ZMod 2)
      (shift : K → ℤ),
    (∀ i : IX, columnDegree (.inl i) = i.1) →
    (∀ (l : Fin (r - 1)) (i : IZ), columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
    (∀ i : IX, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
    (∀ (l : Fin (r - 1)) (i : IZ),
      column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
    (∀ i : IX, basisDegree (.inl i) = i.1) →
    (∀ (l : Fin (r - 1)) (i : IZ), basisDegree (.inr (l, i)) = i.1) →
    (∀ i : K, basisParity i = (basisDegree i : ZMod 2)) →
    (∀ i : IX, shift (.inl i) = 0) →
    (∀ m : Fin (r - 1) × IZ, shift (.inr m) = r) →
    let stride : ℤ := if Even (r : ℤ) then 1 else 2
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
    ∀ (sourceScale targetScale : K → R₀),
    (∀ x : IX, sourceScale (.inl x) = 1) →
    (∀ (l : Fin (r - 1)) (m : IZ),
      sourceScale (.inr (l, m)) = monomial₀ (a l) (stride * (l.val + 1))) →
    (∀ x : IX, targetScale (.inl x) = 1) →
    (∀ (j : Fin (r - 1)) (m : IZ), targetScale (.inr (j, m)) =
      monomial₀ ((qAmplitude r : ℂ) * qPhase r j.val) (centerAmplitudePower r hr)) →
    (∀ j, (column j) (columnDegree j) ≠ 0) →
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
                ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℂ 𝓡] (coeff : QW → Bulk → 𝓡 →ₗ[ℂ] R₀),
                ∀ (Rplus : Subring R₀),
                  (∀ x : R₀, x ∈ Rplus ↔ x ∈ laurentOrderFiltration laur 0) →
                  ∀ (scalarplus : ℂ →+* Rplus),
                    Rplus.subtype.comp scalarplus = algebraMap ℂ R₀ →
                    ∀ (σ : R₀ →+* 𝓡) (π : 𝓡 →+* R₀),
                      (∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = (0, ∅) then x else 0) →
                      (∀ x, π x = coeff 0 (0, ∅) x) →
                      ∀ (Jplus : ℕ → Ideal Rplus) (Ipos : ℕ → Ideal 𝓡),
                        (∀ p x, x ∈ Jplus p ↔ ∀ z k, k < (p : ℤ) → coeff₀ z k x.val = 0) →
                        ∀ (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡) [GradedRing grading],
                          (∀ w x, x ∈ grading w ↔
                            ∀ β ν z k, coeff₀ z k (coeff β ν x) ≠ 0 →
                              curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * du = w.1 ∧
                                bulkParity ν = w.2) →
                          completeSeparatedFilteredGradedRing 𝓡 grading Ipos →
                          (∀ p, (Ipos p).IsTwoSided) →
                          RingHom.ker π = Ipos 1 →
                          let Pplus := K → Rplus
                          let P₀ := K → R₀
                          let P𝓡 := K → 𝓡
                          let bplus := Pi.basisFun Rplus K
                          let b₀ := Pi.basisFun R₀ K
                          let b𝓡 := Pi.basisFun 𝓡 K
                          let grSource (w : ℤ × ZMod 2) :=
                            (Submodule.pi Set.univ (fun i : K =>
                              grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i))).toAddSubgroup
                          let grTarget (w : ℤ × ZMod 2) :=
                            (Submodule.pi Set.univ (fun i : K =>
                              grading (w.1 - (basisDegree i + shift i),
                                w.2 - basisParity i))).toAddSubgroup
                          let extendplus (f : Module.End Rplus Pplus) : Module.End R₀ P₀ :=
                            b₀.constr R₀ (fun j i => (f (bplus j) i).val)
                          let extend (f : Module.End R₀ P₀) : Module.End 𝓡 P𝓡 :=
                            b𝓡.constr ℕ (fun j i => σ (f (b₀ j) i))
                          let reduce (f : Module.End 𝓡 P𝓡) : Module.End R₀ P₀ :=
                            b₀.constr R₀ (fun j i => π (f (b𝓡 j) i))
                          let D (z : IZ) (x : IX) : ℂ :=
                            (bZ z.1).repr ((restrictZ (φX x)) z.1) z.2
                          ∀ (L : Module.End Rplus Pplus),
                          (∀ x y : IX, L (bplus (.inl y)) (.inl x) = if x = y then 1 else 0) →
                          (∀ (x : IX) (m : Fin (r - 1) × IZ), L (bplus (.inr m)) (.inl x) = 0) →
                          (∀ (j : Fin (r - 1)) (z : IZ) (x : IX),
                            L (bplus (.inl x)) (.inr (j, z)) = scalarplus (D z x)) →
                          (∀ (j : Fin (r - 1)) (z : IZ) (l : Fin (r - 1)) (m : IZ),
                            L (bplus (.inr (l, m))) (.inr (j, z)) =
                              if z = m then scalarplus ((ζ ^ (j.val * (l.val + 1)))⁻¹) else 0) →
                          ∀ (bound : K → K → ℤ),
                          (∀ x y : IX, bound (.inl x) (.inl y) = stride * ((r : ℤ) - 1)) →
                          (∀ (x : IX) (l : Fin (r - 1)) (w : IZ),
                            bound (.inl x) (.inr (l, w)) = stride * ((r : ℤ) + l.val)) →
                          (∀ (m : Fin (r - 1) × IZ) (j : K), bound (.inr m) j = stride) →
                          let Sdiag : Module.End 𝓡 P𝓡 :=
                            b𝓡.constr ℕ (fun j => σ (sourceScale j) • b𝓡 j)
                          let Tdiag : Module.End 𝓡 P𝓡 :=
                            b𝓡.constr ℕ (fun j => σ (targetScale j) • b𝓡 j)
                          ∀ (Φ : Module.End 𝓡 P𝓡),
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
                            let M := Ring.inverse Tdiag * Φ * Sdiag
                            LinearMap.IsHomogeneous Φ grSource grTarget 0 ∧ IsUnit Φ ∧
                            (∀ i j, reduce M (b₀ j) i ∈ Rplus) ∧
                            ∀ (M₀ : Module.End Rplus Pplus),
                              (∀ i j, (M₀ (bplus j) i).val = reduce M (b₀ j) i) →
                              let Eexc := M₀ - L
                              let Cplus := Ring.inverse M₀
                              let C₀ := extendplus Cplus
                              let Δ := M - extend (extendplus M₀)
                              let termplus (k : ℕ) :=
                                (-(Ring.inverse L * Eexc)) ^ k * Ring.inverse L
                              let term (k : ℕ) := (-(extend C₀ * Δ)) ^ k * extend C₀
                              IsUnit Sdiag ∧ IsUnit Tdiag ∧ IsUnit L ∧ IsUnit M₀ ∧ IsUnit M ∧
                              (∀ i j, Eexc (bplus j) i ∈ Jplus 1) ∧
                              (∀ i j z k,
                                k < bound i j →
                                coeff₀ z k (Eexc (bplus j) i).val = 0) ∧
                              (∀ n i j, (Cplus - ∑ k ∈ Finset.range n, termplus k) (bplus j) i ∈
                                Jplus n) ∧
                              (∀ i j, Δ (b𝓡 j) i ∈ Ipos 1) ∧
                              (∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n, term k) (b𝓡 j) i ∈
                                Ipos n) ∧
                              Ring.inverse Φ = Sdiag * Ring.inverse M * Ring.inverse Tdiag := by
  intro X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ hUnitX hUnitZ N F H J Λ lat QW curveDegree
    Xt cn HX HZ HC inclZ restrictZ toCenter c IX IZ K φX φZ columnDegree column basisDegree
    basisParity shift hdX hdZ hcX hcZ hgX hgZ hpar hshX hshZ stride du ζ a laur R₀ coeff₀
    monomial₀ sourceScale targetScale hSX hSZ hTX hTZ hcne frame one hone weight P hP chamber
    laurent chamberDegree laurentDegree G tower embed maps hmaps word hword enumeration d
    EvenIndex OddIndex Bulk exponent enumerationSign bulkOrder bulkDegree bulkParity 𝓡 instR instA
    coeff Rplus hRplus scalarplus hscalarplus σ π hσ hπ Jplus Ipos hJplus grading instG hgrading
    hcompl htwo hker Pplus P₀ P𝓡 bplus b₀ b𝓡 grSource grTarget extendplus extend reduce Dm L hLXX
    hLXZ hLZX hLZZ bound hbXX hbXZ hbZ Sdiag Tdiag Φ hΦX hΦZ M
  let E₀ : Bulk := (0, ∅)
  have hθ : ∀ n, weight (enumeration n) = 2 - (d n : ℤ) := by
    intro n
    change (2 - (frame.degree (enumeration n).1 : ℤ) - 2 * (enumeration n).2 : ℤ) =
      2 - ((frame.degree (enumeration n).1 + 2 * (enumeration n).2 : ℕ) : ℤ)
    push_cast
    ring
  have hgT : ∀ w f, f ∈ grSource w ↔
      ∀ i, f i ∈ grading (w.1 - (columnDegree i : ℤ), w.2 - basisParity i) :=
    fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  have hgB : ∀ w f, f ∈ grTarget w ↔ ∀ i, f i ∈ grading
      (w.1 - (basisDegree i + shift i),
        w.2 - basisParity i) :=
    fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  -- the degrees and parities of the entries of `A` and `Φ`
  have hsgn : ∀ ν, enumerationSign ν ≠ 0 := fun ν => bulkKoszulSign_ne_zero _ _
  have hwd : ∀ inp, (column inp) (columnDegree inp) = (column inp) (columnDegree inp) := fun _ => rfl
  have hbasX := directSum_family_basis bX
  have hbasZ := center_family_basis X I r hr codimension bZ
  have hexp := word_projection_exponent_even X I r hr codimension g ω h frame P maps hmaps word hword
    embed (fun _ => rfl)
  have hbase : ∀ (inp : K) (l : Λ) (k : ℤ) (m : J →₀ ℕ), (maps.base (columnDegree inp : ℤ)
      (embed (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))))).val (l, k) m =
        baseColumn maps embed (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))) (l, k) m := by
    intro inp l k m
    rw [baseColumn_def]
  have hcenter : ∀ (j : Fin (r - 1)) (inp : K) (l : Λ) (k : ℤ) (m : J →₀ ℕ),
      (maps.center j (columnDegree inp : ℤ) (embed (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))))).val (l, k) m =
        centerColumn maps embed j (columnDegree inp : ℤ) (word (columnDegree inp) ((column inp) (columnDegree inp))) (l, k) m := by
    intro j inp l k m
    rw [centerColumn_def]
  have hHomΦ := projection_matrix_homogeneous (r := r) (𝓡 := 𝓡)
    (fun z k β ν x => coeff₀ z k (coeff β ν x)) curveDegree du grading hgrading
    (fun β => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g β.val)
    (Subtype.val : QW → Λ) enumeration weight hθ exponent (fun _ => rfl) enumerationSign hsgn
    laurent laurentDegree (fun _ _ => rfl) columnDegree φX (fun i => i.1)
    (fun i => ⟨_, rfl⟩) hbasX.1 (fun i => toCenter (φZ i)) (fun i => i.1)
    (fun i => ⟨_, ordinaryCohomologyPullback_of (Point.continuousMap cn.2.1.hom) i.1 (bZ i.1 i.2)⟩)
    hbasZ.1 basisParity
    (fun i => by
      rcases i with i | ⟨l, i⟩
      · rw [hpar, hgX, hdX]
      · rw [hpar, hgZ, hdZ]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]
        ring)
    (fun i => by rw [hpar, hgX]) (fun l i => by rw [hpar, hgZ])
    (fun i => basisDegree i + shift i)
    (fun i => by
      change basisDegree (.inl i) + shift (.inl i) = _
      rw [hgX, hshX, add_zero])
    (fun l i => by
      change basisDegree (.inr (l, i)) + shift (.inr (l, i)) = _
      rw [hgZ, hshZ])
    (fun inp => maps.base (columnDegree inp : ℤ) (embed (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp)))))
    (fun j inp => maps.center j (columnDegree inp : ℤ) (embed (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp)))))
    (fun inp l k m h => (hexp (columnDegree inp) ((column inp) (columnDegree inp)) l k m).1
      fun h0 => h ((hbase inp l k m).trans h0))
    (fun j inp l k m h => (hexp (columnDegree inp) ((column inp) (columnDegree inp)) l k m).2 j
      fun h0 => h ((hcenter j inp l k m).trans h0))
    b𝓡 rfl Φ hgT hgB (by with_reducible exact hΦX) (by with_reducible exact fun inp j => hΦZ inp j)
  have hE0 : exponent E₀ = 0 := by simp [exponent, E₀]
  have hq0 : ((0 : QW) : Λ) = 0 := ZeroMemClass.coe_zero _
  have hs0' : enumerationSign E₀ = 1 := by
    have hnil : ∀ l : List J, l = [] → bulkKoszulSign weight l.get = 1 := by
      rintro _ rfl
      exact bulkKoszulSign_empty _ _
    exact hnil _ (by simp [E₀])
  -- the reduction of `Φ` at the zero curve class and zero bulk monomial
  obtain ⟨bXX, bXZ, bZX, bZZ⟩ := base_center_initial_columns X I r hr codimension g h bX bZ hUnitX
    hUnitZ frame one hone P hP ω maps hmaps word hword embed (fun _ => rfl) columnDegree column
    hdX hdZ hcX hcZ hcne
  have hΦX0 : ∀ inp k z, (baseColumn maps embed (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp))) (0, k) 0).coeff z =
        ∑ i : IX, coeff₀ z k (π (Φ (b𝓡 inp) (.inl i))) • φX i := by
    intro inp k z
    have e := hΦX inp 0 E₀ z k
    rw [hE0, hq0] at e
    rw [← hbase inp 0 k 0]
    with_reducible refine e.trans ?_
    rw [hs0', one_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hπ]
  have hΦZ0 : ∀ inp j k z, (centerColumn maps embed j (columnDegree inp : ℤ)
      (word (columnDegree inp) ((column inp) (columnDegree inp))) (0, k) 0).coeff z =
        ∑ i : IZ, coeff₀ z k (π (Φ (b𝓡 inp) (.inr (j, i)))) • toCenter (φZ i) := by
    intro inp j k z
    have e := hΦZ inp j 0 E₀ z k
    rw [hE0, hq0] at e
    rw [← hcenter j inp 0 k 0]
    with_reducible refine e.trans ?_
    rw [hs0', one_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hπ]
  have hrestr : ∀ x, toCenter (restrictZ (φX x)) = ∑ w, Dm w x • toCenter (φZ w) := by
    intro x
    have e := congrArg toCenter (directSum_eq_sum_coordinates bZ (restrictZ (φX x)))
    refine e.trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun w _ => map_smul _ _ _
  have hDdeg : ∀ (w : IZ) (x : IX), Dm w x ≠ 0 → w.1 = x.1 := by
    intro w x hne
    by_contra hwx
    refine hne ?_
    change (bZ w.1).repr ((restrictZ (φX x)) w.1) w.2 = 0
    have e : restrictZ (φX x) = _ := ordinaryCohomologyPullback_of (Point.continuousMap inclZ) x.1 (bX x.1 x.2)
    rw [e, DirectSum.of_eq_of_ne _ _ _ hwx, map_zero, Finsupp.zero_apply]
  have hXX : ∀ (x y : IX) (z : ℕ) (k : ℤ), k < stride * ((r : ℤ) - 1) →
      coeff₀ z k (π (Φ (b𝓡 (.inl y)) (.inl x))) =
        if z = 0 ∧ k = 0 then (if x = y then 1 else 0) else 0 :=
    fun x y z k hk => coordinates_of_constant_polynomial φX hbasX.1 _
      (fun z i => coeff₀ z k (π (Φ (b𝓡 (.inl y)) (.inl i)))) (hΦX0 (.inl y) k)
      (fun i => if i = y then 1 else 0) (k = 0) (by
        refine (bXX y k hk).trans ?_
        refine congrArg (fun v => if k = 0 then Polynomial.C v else 0) ?_
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl) z x
  have hXZ : ∀ (x : IX) (l : Fin (r - 1)) (w : IZ) (z : ℕ) (k : ℤ), k < stride * ((r : ℤ) - 1) →
      coeff₀ z k (π (Φ (b𝓡 (.inr (l, w))) (.inl x))) = 0 :=
    fun x l w z k hk => (coordinates_of_constant_polynomial φX hbasX.1 _
      (fun z i => coeff₀ z k (π (Φ (b𝓡 (.inr (l, w))) (.inl i)))) (hΦX0 (.inr (l, w)) k)
      (fun _ => 0) False (by
        exact (bXZ l w k hk).trans (ite_eq_right not_false).symm) z x).trans
          (ite_eq_right fun h => h.2)
  have hZX : ∀ (j : Fin (r - 1)) (w : IZ) (x : IX) (z : ℕ) (k : ℤ), k < centerAmplitudePower r hr + stride →
      coeff₀ z k (π (Φ (b𝓡 (.inl x)) (.inr (j, w)))) =
        if z = 0 ∧ k = centerAmplitudePower r hr then
          (qAmplitude r : ℂ) * qPhase r j.val * Dm w x else 0 :=
    fun j w x z k hk => coordinates_of_constant_polynomial (fun i => toCenter (φZ i)) hbasZ.1 _
      (fun z i => coeff₀ z k (π (Φ (b𝓡 (.inl x)) (.inr (j, i))))) (hΦZ0 (.inl x) j k)
      (fun w => (qAmplitude r : ℂ) * qPhase r j.val * Dm w x) (k = centerAmplitudePower r hr) (by
        refine (bZX j x k hk).trans ?_
        refine congrArg (fun v => if k = centerAmplitudePower r hr then Polynomial.C v else 0) ?_
        refine (congrArg _ (hrestr x)).trans ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _) z w
  have hZZ : ∀ (j : Fin (r - 1)) (w : IZ) (l : Fin (r - 1)) (v : IZ) (z : ℕ) (k : ℤ),
      k < centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1) + stride →
      coeff₀ z k (π (Φ (b𝓡 (.inr (l, v))) (.inr (j, w)))) =
        if z = 0 ∧ k = centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1) then
          (qAmplitude r : ℂ) * qPhase r j.val * ((-1 : ℂ) ^ l.val *
            lambdaPhase r j.val ^ (l.val + 1)) * (if w = v then 1 else 0) else 0 :=
    fun j w l v z k hk => coordinates_of_constant_polynomial (fun i => toCenter (φZ i)) hbasZ.1 _
      (fun z i => coeff₀ z k (π (Φ (b𝓡 (.inr (l, v))) (.inr (j, i))))) (hΦZ0 (.inr (l, v)) j k)
      (fun w => (qAmplitude r : ℂ) * qPhase r j.val * ((-1 : ℂ) ^ l.val *
            lambdaPhase r j.val ^ (l.val + 1)) * (if w = v then 1 else 0))
      (k = centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1)) (by
        refine (bZZ j l v k hk).trans ?_
        refine congrArg (fun v => if k = centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1)
          then Polynomial.C v else 0) ?_
        simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        rfl) z w
  obtain ⟨hUnitΦ, hRedM, hBlock⟩ := column_block r hr coeff curveDegree bulkDegree bulkParity E₀
    (by simp [bulkDegree, E₀]) (by simp [bulkParity, E₀]) grading hgrading σ π hσ hπ Rplus hRplus
    scalarplus hscalarplus Jplus Ipos hJplus hcompl htwo hker (fun i : IX => i.1)
    (fun i : IZ => i.1) columnDegree basisDegree basisParity
    shift hdX hdZ hgX hgZ hpar hshX hshZ stride rfl sourceScale targetScale hSX
    (fun l m => (hSZ l m).trans rfl) hTX (fun j w => (hTZ j w).trans rfl) bplus rfl b₀ rfl b𝓡 rfl
    Dm hDdeg L (by with_reducible exact hLXX) (by with_reducible exact hLXZ)
    (by with_reducible exact hLZX) (by with_reducible exact hLZZ)
    grSource grTarget hgT hgB Φ hHomΦ
    (by with_reducible exact hXX) (by with_reducible exact hXZ) (by with_reducible exact hZX)
    (by with_reducible exact hZZ)
    bound hbXX hbXZ hbZ
  refine ⟨hHomΦ, hUnitΦ, by with_reducible exact hRedM, fun M₀ hM₀ => ?_⟩
  have h := hBlock M₀ (by with_reducible exact hM₀)
  clear hBlock
  intro Eexc Cplus C₀ Δ termplus term
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · with_reducible exact h1
  · with_reducible exact h2
  · with_reducible exact h3
  · with_reducible exact h4
  · with_reducible exact h5
  · with_reducible exact h6
  · with_reducible exact h7
  · with_reducible exact h8
  · with_reducible exact h9
  · with_reducible exact h10
  · with_reducible exact h11

end HodgeAtoms
