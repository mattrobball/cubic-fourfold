module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.center_fourier_connection_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_energy

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.frame_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_readings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.graph_package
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

/-- For a spanning family of input words the signed readings identify the
connection on the geometric completion. -/
theorem finiteSlice_word_connection :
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
            (enum : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
                blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d = ⟨D, degD, wtD, data⟩ →
              let R := coneBulkCompletedAlgebra data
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
                    let K₀ := IX ⊕ (Fin (r - 1) × IZ)
                    let ι₀ : K₀ ≃ K := Equiv.sumCongr (Equiv.refl _)
                      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
                        invFun := fun q => (q.2.1, ⟨q.1, q.2.2⟩)
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    let βT := bXt.reindex ι₀.symm
                    let deg (i : K₀) := columnDegree (ι₀ i)
                    let tower (w : ℤ) := TauCeti.ModuleTower.quotients (R := ℂ)
                      (M := G.1 w) (G.2.1 w) (G.2.2 w)
                    let embed (w : ℤ) : G.1 w →ₗ[ℂ] (tower w).lim :=
                      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
                    ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
                      (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
                        let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                          if δ = 0 ∧ m = 0 then
                            Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                          else 0
                        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree d p R ∧
                          (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) →
                    let point (i : K₀) := embed (deg i) (word (deg i) ((column (ι₀ i)) (deg i)))
                    (∀ w (t : (tower w).lim),
                        ∃ c : K₀ → Λ → (J →₀ ℕ) → Polynomial ℂ,
                          (∀ i, FourierChamberScalarWeight Ct (fun x => lat.1.2.2.2 x) (bulk degree) (w - deg i) (c i)) ∧
                          ∃ value : K₀ → (Λ × ℤ) → (J →₀ ℕ) →
                              Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
                            (∀ i, ∃ scalar, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) scalar ∧
                              FourierChamberScalarAction (bulk degree) scalar
                                (maps.blowup (deg i) (point i)).val (value i)) ∧
                            (maps.blowup w t).val = ∑ i, value i) →
                    ∀ (energy : D →+ ℕ), (∀ n : ℕ, {β | energy β < n}.Finite) →
                    let energyReal : D →+ ℝ := (Nat.castAddMonoidHom ℝ).comp energy
                    ∀ (data₀ : ConeBulkCompletionData ℂ laur.carrier laur.grading D
                        (lat.1.2.2.2.comp D.subtype) energyReal d),
                    let SuperPoly := MvPolynomial EvenIndex ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIndex →₀ ℂ)
                    let CurvePoly := laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ D
                    let Raw := CurvePoly ⊗[ℂ] SuperPoly
                    letI : Ring SuperPoly := Algebra.TensorProduct.instRing
                    letI : Algebra ℂ SuperPoly := Algebra.TensorProduct.instAlgebra
                    letI : Ring CurvePoly := Algebra.TensorProduct.instRing
                    letI : Algebra ℂ CurvePoly := Algebra.TensorProduct.instAlgebra
                    letI : Ring Raw := Algebra.TensorProduct.instRing
                    letI : Algebra ℂ Raw := Algebra.TensorProduct.instAlgebra
                    let 𝓡 := degreewiseBulkCoordinateCompletion data₀.quotData
                    let cf₀ := coneBulkCoefficient data₀
                    let b𝓡 := Pi.basisFun 𝓡 K₀
                    let root : ℤ := s
                    let coeff₀ := laur.presentation.coefficient
                    (∃ e : 𝓡 ≃ₐ[ℂ] R, ∀ (β : D) (ν : Bulk) x,
                      coneBulkCoefficient data β ν (e x) = cf₀ β ν x) →
                    (∃ (A Φ : Module.End 𝓡 (K₀ → 𝓡)), IsUnit A ∧ IsUnit Φ ∧
                      (∀ inp i (β : D) ν z k, coeff₀ z k (cf₀ β ν (A (b𝓡 inp) i)) =
                        sign ν • βT.repr ((if root ∣ k then (maps.blowup _ (point inp)).val
                          ((β.val.1, ![β.val.2 0, β.val.2 1 - k / root, k / root]), 0) (exponent ν) else 0).coeff z) i) ∧
                      (∀ inp (i : IX) (β : D) ν z k, coeff₀ z k (cf₀ β ν (Φ (b𝓡 inp) (.inl i))) =
                        sign ν • (bX i.1).repr
                          (((maps.base _ (point inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) ∧
                      (∀ inp j (i : IZ) (β : D) ν z k, coeff₀ z k (cf₀ β ν (Φ (b𝓡 inp) (.inr (j, i)))) =
                        sign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                          (((maps.center j _ (point inp)).val (β.val, k) (exponent ν)).coeff z) i.1) i.2)) →
                    let sourceGenerators := laurentConeBulkGenerators du laur D degD wtD d data
                    letI : CommRing laur.1 := laur.2.1
                    letI : Algebra ℂ laur.1 := laur.2.2.1
                    ∀ [topR : TopologicalSpace R],
                      LaurentConeBulkCoordinatesOn du laur D degD wtD d data R topR
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1 sourceGenerators.2.2.2 →
                    ∀
                      (ops : LaurentConeBulkOperators R D d sourceGenerators.1 sourceGenerators.2.1
                        sourceGenerators.2.2.1 sourceGenerators.2.2.2)
                      (gr : ℤ × ZMod 2 → Submodule ℂ R) [GradedRing gr]
                      [SupercommutativeAlgebra R gr] (U : ZMod 2 → Submodule ℂ R)
                      [GradedAlgebra U] (F₀ : ℕ → Ideal R),
                      IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) gr U F₀ →
                      finiteSliceMasterColumns X I r hr codimension g h bX bZ bXt degree P R gr U F₀
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1
                        sourceGenerators.2.2.2 d ops
                        (productCoeffLinear laur data (AlgEquiv.refl (R := ℂ) (A₁ := ↥R)) (fun β : D => β.val) enum.symm)
                        (fun i k => Ψ (B k) (Sum.inl i))
                        (fun j i k => Ψ (B k) (Sum.inr ⟨i.1, (j, i.2)⟩)) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
  refine fun columnDegree column hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt ω enum
    wtD data heq maps hmaps Ψ hread => ?_
  intro K₀ ι₀ βT deg tower embed word hword point₀ hspan
  refine fun energy henfin data₀ hw hmat => ?_
  with_reducible_and_instances
    have graph := @finiteSlice_regular_graph_of_package X I _ _ r hr codimension g h ιX ιZ
      bX bZ N _ _ instK orderK columnDegree b degree P bXt (fun i => ⟨_, hbXt i⟩)
      ω enum wtD data maps hmaps Ψ hread point₀ hspan energy henfin data₀ hw hmat
    intro gens topR htop
    exact @finiteSlice_frame_connection X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK columnDegree column hcl hcr hvl hvr
      b one degree hb1 hbdeg P hP bXt hbXt ω enum wtD data heq maps hmaps Ψ
      word hword energy henfin data₀ graph topR htop

end HodgeAtoms
