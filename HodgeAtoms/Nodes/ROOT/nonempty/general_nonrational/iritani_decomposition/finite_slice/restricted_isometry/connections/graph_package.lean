module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.integral_readings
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.chamber_scalar.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of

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

/-- Read the regular comparison on the integral frame and on arbitrary related triples. -/
theorem finiteSlice_regular_graph_of_package :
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
    ∀ (columnDegree : K → ℕ) (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        ∀ (bXt : Module.Basis K ℂ HT),
          (∀ i, ∃ α, bXt i = DirectSum.of _ (columnDegree i) α) →
          ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
            (enum : {n : ℕ // 0 < n} ≃ J),
              let d (n : {n : ℕ // 0 < n}) : ℕ := degree (enum n).1 + 2 * (enum n).2
              let degD := lat.1.2.2.2.comp D.subtype
              ∀ (wtD : D →+ ℝ)
                (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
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
                    let weight (ν : Bulk) : ℤ :=
                      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
                        ∑ n ∈ ν.2, (2 - (d n.val : ℤ))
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
                    ∀ (point : ∀ i, (tower (deg i)).lim),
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
                    ∃ (e : 𝓡 ≃ₐ[ℂ] R) (A₁ Φ : Module.End 𝓡 (K₀ → 𝓡))
                      (BX : Module.Basis IX ℂ HX) (BC : Module.Basis IZ ℂ HC),
                      IsUnit A₁ ∧ (∀ i, BX i = φX i) ∧ (∀ i, BC i = φZ i) ∧
                      (∀ (β : D) (ν : Bulk) x, coneBulkCoefficient data β ν (e x) = cf₀ β ν x) ∧
                      (∀ inp i (β : D) ν z k, coeff₀ z k (cf₀ β ν (A₁ (b𝓡 inp) i)) =
                        sign ν • βT.repr ((if root ∣ k then (maps.blowup _ (point inp)).val
                          ((β.val.1, ![β.val.2 0, β.val.2 1 - k / root, k / root]), 0) (exponent ν) else 0).coeff z) i) ∧
                      (∀ inp (i : IX) (β : D) ν z k, coeff₀ z k (cf₀ β ν (Φ (b𝓡 inp) (.inl i))) =
                        sign ν • (bX i.1).repr
                          (((maps.base _ (point inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) ∧
                      (∀ inp j (i : IZ) (β : D) ν z k, coeff₀ z k (cf₀ β ν (Φ (b𝓡 inp) (.inr (j, i)))) =
                        sign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                          (((maps.center j _ (point inp)).val (β.val, k) (exponent ν)).coeff z) i.1) i.2) ∧
                      (∀ i k, Ψ (B (ι₀ k)) (ι₀ i) = e ((Φ * Ring.inverse A₁) (b𝓡 k) i)) ∧
                      ∀ (x y : K₀ → 𝓡) (w : ℤ)
                        (t : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT)
                        (u : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX)
                        (v : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC),
                        LaurentFourierComparison maps (fun l => (sub.1 l.1, sub.2 l.1))
                          {l | laurent l} laurentDegree (bulk degree) w t u v →
                        (∀ (β : D) ν z k, (t (β.val,k) (exponent ν)).coeff z =
                          sign ν • ∑ i, coeff₀ z k (cf₀ β ν (x i)) • bXt (ι₀ i)) →
                        (∀ (β : D) ν z k, (u (β.val,k) (exponent ν)).coeff z =
                          sign ν • ∑ i, coeff₀ z k (cf₀ β ν (y (.inl i))) • φX i) →
                        (∀ j (β : D) ν z k, (v j (β.val,k) (exponent ν)).coeff z =
                          sign ν • ∑ i, coeff₀ z k (cf₀ β ν (y (.inr (j,i)))) • φZ i) →
                        (Φ * Ring.inverse A₁) x = y := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ
    columnDegree b degree P bXt hbXt ω enum d
  intro degD wtD data R B EvenIndex OddIndex Bulk exponent sign coeff chamber laurent chamberDegree
    laurentDegree G maps hmaps Ψ hread weight
    K₀ ι₀ βT deg tower point₀ hframe energy henfin energyReal data₀ SuperPoly CurvePoly Raw R₀ cf₀ B₀ root₀ coeff₀ hw H4
  let _ : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let _ : Smooth X.over.hom := X.smooth
  let _ : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  let _ : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (Torus).X W[X.over,I] := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let _ : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  have hscalar₀ := completedFourierProjections_chamber_scalar X I r hr codimension g ω h N
  extract_lets +merge +useContext -descend at hscalar₀
  have hscalar₁ := hscalar₀ b degree P
  extract_lets +merge +useContext -descend at hscalar₁
  have hscalar := hscalar₁ maps hmaps
  refine H4.elim fun A₁ h2 => h2.elim fun Φ h2 => ?_
  refine Exists.elim hw fun e he => ?_
  let cfA (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (x : R₀) := laur.presentation.coefficient z k (cf₀ β ν x)
  let cfB (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (x : R) := coeff x β ν z k
  have heq : ∀ β ν z k x, cfB β ν z k (e x) = cfA β ν z k x :=
    by with_reducible exact fun β ν z k x => congrArg (laur.presentation.coefficient z k) (he β ν x)
  have hrfin : ∀ c : ℝ, {β : D | energyReal β < c}.Finite := fun c =>
    (henfin ⌈c⌉₊).subset fun β (hβ : (energy β : ℝ) < c) =>
      Nat.cast_lt.mp (hβ.trans_le (Nat.le_ceil c))
  let _ := Classical.choice (nonempty_hasAntidiagonal_of_energy energy henfin)
  have hdu : du < 0 := by dsimp only [du]; split <;> norm_num
  have hs : s ≠ 0 := ramificationIndex_ne_zero (r : ℤ) (by exact_mod_cast hr)
  have hθ : ∀ n, bulk degree (enum n) = 2 - (d n : ℤ) := by
    intro n
    dsimp only [bulk, d]
    push_cast
    ring
  refine (exists_directSum_basis bX).elim fun BX hBX => ?_
  refine (exists_center_basis X I r hr codimension bZ).elim fun BC hBC => ?_
  have hsub := blowupSubstitution_mem_of_mem_chamber (X := X.over) I r hr codimension _ g s
  have hzero : ∀ x ∈ D, x.2 2 = 0 :=
    fun _ hx => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hx
  have hwt := weight_blowupSubstitution X I r hr codimension g
  have hrange : (↑D : Set Λ) = Set.range (Subtype.val : D → Λ) := by
    ext x
    rw [Set.mem_range]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
  have bt : ∀ i, βT i = bXt (ι₀ i) := by
    intro i
    exact Module.Basis.reindex_apply bXt ι₀.symm i
  have hiX : ∀ i : IX, ι₀ (.inl i) = Sum.inl i := fun _ => rfl
  have hiZ : ∀ j (i : IZ), ι₀ (.inr (j,i)) = Sum.inr ⟨i.1, j, i.2⟩ := fun _ _ => rfl
  have hprod (f : Λ →+ Λ) (g : Λ →+ ℤ) :
      ⇑(f.prod g) = fun l => (f l, g l) := funext (AddMonoidHom.prod_apply f g)
  with_reducible_and_instances
    have hg₀ := finiteSlice_integral_comparison_of_readings (wtM := energyReal)
      (M := ↥D) (N := NX) (J := J) (degM := lat.1.2.2.2.comp D.subtype) (d := d) hrfin hdu laur data₀
    have hg₁ := hg₀ s hs (↑Ct : Set Λ) (↑D : Set Λ) (Subtype.val : D → Λ) Subtype.val_injective
      (fun _ _ => rfl) hrange
      hsub hzero (fun x => lat.1.2.2.2 x) hwt (fun _ => rfl)
    have hg₂ := hg₁ enum (bulk degree) hθ exponent (fun _ => rfl) sign (fun _ => rfl)
    have hg₃ := @hg₂ Xt X cn.1 _ _ _ G r maps IX IZ _ _
    have hg₄ := hg₃ βT deg BX BC point₀
    have hg := hg₄ A₁ Φ h2.1
    simp only [hprod] at hg
    have hgRead := hg h2.2.2.1
      (fun i j β ν z k => (h2.2.2.2.1 i j β ν z k).trans
        (congrArg (sign ν • ·) (hBX.2 _ j).symm))
      (fun i a j β ν z k => (h2.2.2.2.2 i a j β ν z k).trans
        (congrArg (sign ν • ·) (hBC.2 _ j).symm))
    have graph := hgRead (by
      intro u c hu
      have hsc := hscalar u c hu
      refine hsc.elim fun cT ht => ht.elim fun cL hh => ?_
      refine ⟨cT, cL, hh.1, hh.2.1, ?_⟩
      intro w x
      have hact := hh.2.2 w x
      refine hact.elim fun y hy => ?_
      exact ⟨y, hy.1, hy.2.1, hy.2.2⟩) hframe
    let TP := (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT
    let XP := (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX
    let ZP := Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC
    have tr := finiteSlice_regular_matrix (A := ↥R₀) (B := ↥R) (K := K) (IX := IX) (IZ := IZ) (Jc := Fin (r-1))
      bXt columnDegree φX φZ e ι₀ (D := ↥D) (M := Bulk) (T := TP) (X := XP) (Z := ZP) cfA cfB heq sign
      (fun v β ν z k => (v (β.val,k) (exponent ν)).coeff z)
      (fun v β ν z k => (v (β.val,k) (exponent ν)).coeff z)
      (fun v j β ν z k => (v j (β.val,k) (exponent ν)).coeff z)
      (LaurentFourierComparison maps (fun l => (sub.1 l.1, sub.2 l.1)) {l | laurent l}
        laurentDegree (bulk degree))
      (Φ * Ring.inverse A₁) (fun i k => Ψ (B k) i)
    have bx := hBX.1
    have bc := hBC.1
    simp only [bt, bx, bc] at graph
    have tt := tr graph
    simp only [hiX, hiZ] at tt
    exact ⟨e,A₁,Φ,BX,BC,h2.1,bx,bc,he,h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2,tt hread,graph⟩

end HodgeAtoms
