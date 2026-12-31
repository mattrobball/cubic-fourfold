module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.bulk_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.divisor_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.product_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.zero_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.column_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api
import HodgeAtoms.Nodes.def.iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.def.iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.def.iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_divisor_base_derivatives.repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.finite_sum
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

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis degreewiseBulkCoordinateCompletion
/-- The base chart reads the divisor derivative of a single homogeneous word from the corresponding regular product. -/
theorem finiteSlice_word_divisor_base_derivatives :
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
                    let basepoint (i : K₀) := embed (deg i) (word (deg i) ((column (ι₀ i)) (deg i)))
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
                      IsActualConeBulkStructure data (@AlgEquiv.refl ℂ ↥R _ _ _) gr U F₀ →
  let C := productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) (fun β : D => β.val) enum.symm
  let z := sourceGenerators.1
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
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
  let curve (Y : SmoothProjectiveComplexVariety) (exp : Cur[Y] → Λ × ℤ)
      (c : Multiplicative Cur[Y] → R) : Prop :=
    ∀ β n l m, C n l m (c β) = if n = 0 ∧ l = exp β.toAdd ∧ m = 0 then 1 else 0
  let reg (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ x, φ i = DirectSum.of _ (e i) x)
      (c : Multiplicative Cur[Y] → R) (u : Fin (L + 1) → R)
      (star : (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y]) →+ (R ⊗[ℂ] Sing[Y])) : Prop :=
    finiteSliceRegularProduct R gr U F₀ Y φ e hφ c u star ∧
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
    (cX : Multiplicative Cur[X] → R) (uX : Fin (LX + 1) → R)
    (mX : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X])),
    curve X (fun β => la (ex.1 β)) cX →
    reg X φXq eXq hφXq cX uX mX →
    FourierCoefficientReindex la P.source.primary (point X φXq uX) →
    ∀ (Rₐ : Type) (e : Rₐ → R) (cf : D → Bulk → Rₐ → laur.carrier),
      (∀ β ν x, coneBulkCoefficient data β ν (e x) = cf β ν x) →
                    ∀ (inp : K₀) (y : K₀ → Rₐ),
                      (∀ (i : IX) (β : D) ν z k, laur.presentation.coefficient z k (cf β ν (y (.inl i))) =
                        sign ν • (bX i.1).repr
                          (((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) →
    let u := ∑ i, e (y (.inl i)) ⊗ₜ[ℂ] basisX i
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let qvar : Λ := (0, ![0,1,-1])
    let θ := bulk degree
    ∀ (ξ : Ξ₀) (dη : Λ × ℤ →+ ℂ), (∀ l : Λ × ℤ, dη l = w4.1 ξ l.1 + (l.2 : ℂ) * w4.2.2 ξ) → dη (0, (s : ℤ)) = -dη (incl qvar) →
    ∀ (w : ℤ) (q : (tower w).lim),
          let DX : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ)
          let DXt : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ)
          let DZ : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
            DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ)
          (∀ {K : ℕ} (c : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
            (deg : Fin K → ℕ), (∀ i, ∃ e, c i = DirectSum.of _ (deg i) e) →
            ∀ B cor, OrdinaryFundamentalSolutionInputs X B cor →
            ∀ τ, FourierCoefficientReindex la P.source.primary τ →
              (maps.base w q).val =
                divisorVPrime X θ (fun d => la (ex.1 d)) (fun _ => 1) c deg B cor dη DX τ
                  (maps.base _ (basepoint inp)).val) →
        (∀ p : ↥D × Bulk × ℕ × ℤ, tensorCoefficient (betti X).toLinearMap (C p.2.2.1 (p.1.val,p.2.2.2) (exponent p.2.1))
          ((TensorProduct.comm ℂ Sing[X] R).symm (up X φXq uX mX (ops.curveDerivation (χ ξ) (w4.2.2 ξ)) (κX ξ) u)) =
          ((maps.base w q).val (p.1.val,p.2.2.2) (exponent p.2.1)).coeff p.2.2.1) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
  intro F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ
    toCenter φX φZ c
  intro cd col hcl hcr hvl hvr
  intro parity b one degree hb1 hbdeg P hP bXt hbXt ω enum d degD wtD data heq
  intro R B EvenIndex OddIndex Bulk exponent sign coeff chamber laurent chamberDegree
    laurentDegree G
  intro maps hmaps
  intro K₀ ι₀ βT deg tower embed word hword basepoint gens
  intro topR hcoord ops gr _ _ U _ F₀ hact
  intro C z Ξ₀ basisX basisZ basisT g₀ w4 χ kir betti κX κT κZ ex la scale curve reg
    point up
  intro LX φXq eXq hφXq hunitXq cX uX mX hcurv hreg huX Rₐ e cf he inp y rx
  intro u incl qvar θ ξ dη hdη hρs w q DX DXt DZ hprem
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hEex := Stack.exists_ample_invertibleSheaf_of_smooth_projective X.over
    (TopologicalSpace.dim X.over.left)
  let E := hEex.choose
  have hE := hEex.choose_spec
  have hIn0 := exists_ordinaryFundamentalSolutionInputs X
    (φXq.map (DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℚ (TopCat.of (ComplexPoint X.over)) n).toLinearEquiv))
  let B := hIn0.choose
  let cor := hIn0.choose_spec.choose
  have hIn := hIn0.choose_spec.choose_spec
  have hwt : (∀ β : D, β ≠ 0 → 0 < wtD β) ∧
      (∀ B' : ℝ, {β : D | wtD β < B'}.Finite) := by
    have hwb := blowupTargetCompletion_weight_bounds ℂ X.over I r hr codimension
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ω d
    rw [heq] at hwb
    exact hwb
  have hdu : du < 0 := by
    show (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0
    split_ifs <;> norm_num
  letI : Finset.HasAntidiagonal D :=
    Classical.choice (nonempty_hasAntidiagonal_of_weight wtD hwt.1 hwt.2)
  have hhv : ∀ l m n, ((maps.base _ (basepoint inp)).val l m).coeff n =
      tensorCoefficient (betti X).toLinearMap (C n l m)
        ((TensorProduct.comm ℂ Sing[X] R).symm u) := by
    have hθ : ∀ j, bulk degree j = 2 - ((d (enum.symm j) : ℕ) : ℤ) := by
      intro j
      show 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ) =
        2 - ((degree (enum (enum.symm j)).1 + 2 * (enum (enum.symm j)).2 : ℕ) : ℤ)
      rw [Equiv.apply_symm_apply]
      push_cast
      ring
    have hsupp : ∀ l m, l.1 ∉ Set.range (fun β : D => β.val) ∨
        (∃ j, Odd (bulk degree j) ∧ 1 < m j) →
        ((maps.base _ (basepoint inp)).val) l m = 0 := by
      intro l m hl
      exact (mem_fourierTargetPositivePiece_iff.1 (maps.base _ (basepoint inp)).2).1 l m (by
        rcases hl with hl | hl
        · exact Or.inl (fun hla => hl ⟨⟨l.1, hla⟩, rfl⟩)
        · exact Or.inr hl)
    have hpf := finiteSlice_product_frame_reading laur data (@AlgEquiv.refl ℂ R _ _ _)
      (fun β : D => β.val) enum.symm Subtype.val_injective (bulk degree) hθ
      (fun i => betti X (basisX i)) (fun i => e (y (.inl i)))
      ((maps.base _ (basepoint inp)).val) hsupp (by
      intro β ν n k
      simp only [AlgEquiv.coe_refl, id_eq]
      have hexpν : (Finsupp.sum ν.1 (fun i r => Finsupp.single (enum.symm.symm i.val) r) +
          ∑ i ∈ ν.2, Finsupp.single (enum.symm.symm i.val) 1) = exponent ν := by
        dsimp only [exponent]
        simp only [Equiv.symm_symm]
        try rfl
      rw [hexpν]
      conv_rhs =>
        rw [show ((ν.2.sort (· ≤ ·)).map (fun i => enum.symm.symm i.val)) =
          ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)) from by
          simp only [Equiv.symm_symm]]
      set t := ((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff n with ht
      have hbX : ∀ i : IX, betti X (basisX i) = DirectSum.of _ i.1 (bX i.1 i.2) := by
        intro i
        exact (finiteSlice_cochain_bases X).2.1 i.1 (bX i.1 i.2)
      haveI : ∀ q, Finite (ιX q) := fun q =>
        Finite.of_injective (fun i => (⟨q, i⟩ : Σ q, ιX q))
          (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      haveI : ∀ q, Fintype (ιX q) := fun q => Fintype.ofFinite _
      have hexp_t : t = ∑ i : IX, ((bX i.1).repr (t i.1) i.2) • betti X (basisX i) := by
        have hsum : ∀ i : IX, ((bX i.1).repr (t i.1) i.2) • betti X (basisX i) =
            ((bX i.1).repr (t i.1) i.2) • DirectSum.of _ i.1 (bX i.1 i.2) :=
          fun i => by rw [hbX i]
        rw [Finset.sum_congr rfl (fun i _ => hsum i)]
        have h1 : ∀ q : ℕ, (DirectSum.of _ q (t q) : HX) =
            ∑ idx, ((bX q).repr (t q) idx) • (DirectSum.of _ q (bX q idx) : HX) := by
          intro q
          conv_lhs => rw [← (bX q).sum_repr (t q)]
          rw [map_sum]
          exact Finset.sum_congr rfl fun idx _ => by rw [DirectSum.of_smul]
        calc t = ∑ q ∈ t.support, DirectSum.of _ q (t q) :=
              (DirectSum.sum_support_of t).symm
          _ = ∑ q ∈ t.support, ∑ idx, ((bX q).repr (t q) idx) •
                DirectSum.of _ q (bX q idx) :=
              Finset.sum_congr rfl fun q _ => h1 q
          _ = ∑ i ∈ t.support.sigma (fun q => Finset.univ),
                ((bX i.1).repr (t i.1) i.2) • (DirectSum.of _ i.1 (bX i.1 i.2) : HX) := by
              rw [Finset.sum_sigma]
          _ = ∑ i : IX, ((bX i.1).repr (t i.1) i.2) •
                (DirectSum.of _ i.1 (bX i.1 i.2) : HX) :=
              Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
                have hq : t i.1 = 0 := by
                  by_contra hne
                  exact hi (Finset.mem_sigma.mpr
                    ⟨DFinsupp.mem_support_iff.mpr hne, Finset.mem_univ _⟩)
                simp [hq])
      have hcoeff : ∀ i : IX, laur.presentation.coefficient n k
            (coneBulkCoefficient data β ν (e (y (.inl i)))) =
          bulkKoszulSign (bulk degree) ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get •
            ((bX i.1).repr (t i.1) i.2) := by
        intro i
        rw [he]
        exact rx i β ν n k
      have hsign : bulkKoszulSign (bulk degree) ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get *
          bulkKoszulSign (bulk degree) ((ν.2.sort (· ≤ ·)).map (fun i => enum i.val)).get = 1 := by
        rw [bulkKoszulSign_pow_eq, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hexp_t, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzz : ∀ (s : ℤ) (r : ℂ) (z : HX), (s • r) • z = s • (r • z) := by
        intro s r z
        rw [← Int.cast_smul_eq_zsmul (R := ℂ) s r,
          ← Int.cast_smul_eq_zsmul (R := ℂ) s (r • z), smul_eq_mul, smul_smul]
      rw [hcoeff i, hzz, smul_smul, hsign, one_smul]
  )
    intro l m n
    rw [hpf l m n, show u = ∑ i, e (y (.inl i)) ⊗ₜ[ℂ] basisX i from rfl, map_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.comm_symm_tmul, tensorCoefficient_tmul, tensorCoefficient_tmul]
    rfl
  have hid := finiteSlice_regular_identity_coefficients (φ := φXq) (deg := eXq)
    (hφ := hφXq) (hunit := hunitXq) d hdu laur data hwt.1 hwt.2 gr U F₀ E hE cX uX mX
    hreg.1 gens.1 gens.2.1 gens.2.2.1 gens.2.2.2 hcoord rfl ops hact (fun β : D => β.val)
    Subtype.val_injective (fun x y => rfl) enum.symm (fun β => la (ex.1 β))
    (by
      intro β n l m
      have h := hcurv β n l m
      by_cases hc : n = 0 ∧ l = la (ex.1 β.toAdd) ∧ m = 0
      · rw [if_pos hc] at h ⊢; exact h
      · rw [if_neg hc] at h ⊢; exact h) hreg.2
    B cor hIn κX χ (fun ξ => w4.2.2 ξ) (enum ⟨1, by decide⟩) ξ (w4.1 ξ) (fun q => rfl)
    dη hdη u ((maps.base _ (basepoint inp)).val) (by
      intro b
      refine Or.inl ?_
      have hexp : ∀ dq : effectiveNumericalCurveClasses X.structureMap,
          (la (ex.1 dq)).1 = (dq.val, (0 : Fin 3 → ℤ)) := by
        intro dq
        rw [show ex.1 dq = (dq.val, (0 : Fin 3 → ℤ)) from
          masterFourierNovikovExponents_fst_apply X I r hr codimension g dq]
        exact (blowupSubstitutionCoordinates_base NX s dq.val).1
      have hfin1 : {a : D | wtD a ≤ wtD b}.Finite := by
        refine (hwt.2 (wtD b + 1)).subset fun a ha => ?_
        show wtD a < wtD b + 1
        exact lt_of_le_of_lt ha (lt_add_one _)
      refine ((hfin1.image Subtype.val).preimage
        (f := fun dq : effectiveNumericalCurveClasses X.structureMap =>
          (dq.val, (0 : Fin 3 → ℤ))) ?_).subset ?_
      · intro d₁ _ d₂ _ h
        exact Subtype.ext (congrArg Prod.fst h)
      · rintro dq ⟨a, ha, hwt⟩
        exact ⟨a, hwt, by
          show a.val = (dq.val, (0 : Fin 3 → ℤ))
          rw [← hexp dq]
          exact ha⟩) hhv
  have hz : (∑ i, C 0 0 0 (uX i) •
      ((quantumPoincareBasis X φXq).1.map (betti X)) i) = 0 := by
    have hsne : s ≠ 0 := (ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)).ne'
    have hprim : P.source.primary 0 0 = 0 :=
      (geometricFourierUnitFactorization_primary_zero X I r hr codimension g ω N
        b one degree hbdeg P hP).1
    have hpt : point X φXq uX 0 0 = 0 := by
      rw [fourierCoefficientReindex_eq_fibreSum huX 0 0]
      have hsingle : SourceMapInjective.fibreSum la (fun dq => P.source.primary dq 0) 0 =
          P.source.primary 0 0 := by
        refine fibreSum_eq_single la _ (x := (0 : Λ)) (Prod.ext (map_zero _) (map_zero _)) ?_
        intro y hy _
        apply blowupSubstitutionCoordinates_injective NX s hsne
        have h0 : la (0 : Λ) = 0 := Prod.ext (map_zero _) (map_zero _)
        exact hy.trans h0.symm
      rw [hsingle]
      exact hprim
    rw [← hpt]
    show (∑ i, C 0 0 0 (uX i) • ((quantumPoincareBasis X φXq).1.map (betti X)) i) =
      ∑ i, C 0 0 0 (uX i) • betti X ((quantumPoincareBasis X φXq).1 i)
    exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.map_apply]
  have hκX : ∃ w, κX ξ = DirectSum.of _ 2 w :=
    ⟨(cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
      (ConcreteCategory.hom (kir.1 2) ξ),
    congrLinearEquiv_symm_of
      (fun n => (cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) n).toLinearEquiv)
      2 (ConcreteCategory.hom (kir.1 2) ξ)⟩
  have hκ : ∀ i, ((quantumPoincareBasis X φXq).1).repr (κX ξ) i ≠ 0 → eXq i = 2 := by
    intro i hi
    by_contra hne
    exact hi (basis_repr_eq_zero_of_homogeneous
      (β := fun n => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n))
      (quantumPoincareBasis X φXq).1 eXq
      (fun j => quantumPoincareBasis_homogeneous X φXq eXq hφXq j) hκX i hne)

  intro p
  have h2 := (hid hκ (Prod.snd (Prod.snd p)).1 ((Prod.fst p).val, (Prod.snd (Prod.snd p)).2)
    (exponent (Prod.snd p).1)).2
  refine h2.trans ?_
  have hdeg : ∀ i, ∃ z, ((quantumPoincareBasis X φXq).1.map (betti X)) i =
      DirectSum.of _ (eXq i) z := by
    intro i
    obtain ⟨a, ha⟩ := quantumPoincareBasis_homogeneous X φXq eXq hφXq i
    refine ⟨(cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) (eXq i)).hom a, ?_⟩
    rw [Module.Basis.map_apply, ha]
    exact congrLinearEquiv_of _ _ _
  have hprem' := hprem ((quantumPoincareBasis X φXq).1.map (betti X)) eXq hdeg B cor hIn
    (point X φXq uX) huX
  rw [hprem']
  letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom)
  letI : T2Space (ComplexPoint X.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen X.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation
          (f := X.over.hom))) z w)
  letI : SecondCountableTopology (ComplexPoint X.over) :=
    ComplexPoint.secondCountableTopology X.over
  have hg := finiteSlice_zero_character ((quantumPoincareBasis X φXq).1.map (betti X)) eXq
      (fun i l m => C 0 l m (uX i)) 0
      (fun i (dd : effectiveNumericalCurveClasses X.structureMap) =>
        (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose
        ((HomologicalComplex.homologyMapIso
            (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint X.over))).1 2).hom.hom
          ((complexCoefficients (ComplexPoint X.over) 2).1.1
            ((HomologicalComplex.homologyMapIso
                (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint X.over))).1 2).inv.hom
              ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X.over)) 2).hom
                (DirectSum.component ℚ ℕ
                  (fun r => ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) r)) 2
                  (φXq i)))))) dd.1) hz
  refine congrArg (fun f : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX =>
    (f (p.1.val, p.2.2.2) (exponent p.2.1)).coeff p.2.2.1) ?_
  congr 1
  · funext j
    show 2 - ((d (enum.symm j) : ℕ) : ℤ) = 2 - (degree j.1 : ℤ) - 2 * (j.2 : ℤ)
    have hdj : d (enum.symm j) = degree j.1 + 2 * j.2 := by
      show degree (enum (enum.symm j)).1 + 2 * (enum (enum.symm j)).2 = degree j.1 + 2 * j.2
      rw [Equiv.apply_symm_apply]
    rw [hdj]
    push_cast
    ring
  · funext dd
    exact hg.1 dd
  · exact LinearEquiv.apply_symm_apply (betti X) _
  · funext l m
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans ((hg.2 l m).trans
      (Finset.sum_congr rfl fun i _ => by rw [Module.Basis.map_apply]))
    split_ifs with h <;> rw [Module.Basis.map_apply]

end HodgeAtoms
