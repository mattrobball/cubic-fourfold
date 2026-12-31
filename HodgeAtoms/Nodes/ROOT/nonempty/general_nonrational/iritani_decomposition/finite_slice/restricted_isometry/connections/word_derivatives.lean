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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_source_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_base_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_blowup_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_divisor_base_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_divisor_blowup_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_divisor_center_derivatives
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
/-- Both derivatives of one homogeneous input word have a common projected
representative, with the signed readings in the cochain model. -/
theorem finiteSlice_word_derivatives :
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
  let shift (j : Fin (r - 1)) (l : Λ × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ) : Ord[cn.1] :=
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    let constants := fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1
    let hj : Ord[cn.1] :=
      DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom constants.2.2)
    (if l = 0 ∧ m = 0 then hj else 0) -
      (if l = (0, -stride) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • (1 : Ord[cn.1]) else 0)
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
    (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
    (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
    (cX : Multiplicative Cur[X] → R) (uX : Fin (LX + 1) → R)
    (mX : (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]) →+ (R ⊗[ℂ] Sing[X]))
    (cXt : Multiplicative Cur[Xt] → R) (uXt : Fin (LXt + 1) → R)
    (mXt : (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]) →+ (R ⊗[ℂ] Sing[Xt]))
    (cZ : Multiplicative Cur[cn.1] → R) (uZ : Fin (r - 1) → Fin (LZ + 1) → R)
    (mZ : Fin (r - 1) → (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1]) →+ (R ⊗[ℂ] Sing[cn.1])),
    curve X (fun β => la (ex.1 β)) cX →
    curve Xt (fun β => la (ex.2.1 β)) cXt →
    curve cn.1 (fun β => scale (ex.2.2 β)) cZ →
    reg X φXq eXq hφXq cX uX mX →
    reg Xt φXtq eXtq hφXtq cXt uXt mXt →
    (∀ j, reg cn.1 φZq eZq hφZq cZ (uZ j) (mZ j)) →
    FourierCoefficientReindex la P.source.primary (point X φXq uX) →
    FourierCoefficientReindex la P.blowup.primary (point Xt φXtq uXt) →
    (∀ j, FourierCoefficientReindex scale (P.center j).primary
      (fun l m => point cn.1 φZq (uZ j) l m - shift j l m)) →
    ∀ (Rₐ : Type) (e : Rₐ → R) (cf : D → Bulk → Rₐ → laur.carrier),
      (∀ β ν x, coneBulkCoefficient data β ν (e x) = cf β ν x) →
                    ∀ (inp : K₀) (x y : K₀ → Rₐ),
                      (∀ i (β : D) ν z k, laur.presentation.coefficient z k (cf β ν (x i)) =
                        sign ν • βT.repr ((if (s : ℤ) ∣ k then (maps.blowup _ (basepoint inp)).val
                          ((β.val.1, ![β.val.2 0, β.val.2 1 - k / s, k / s]), 0) (exponent ν) else 0).coeff z) i) →
                      (∀ (i : IX) (β : D) ν z k, laur.presentation.coefficient z k (cf β ν (y (.inl i))) =
                        sign ν • (bX i.1).repr
                          (((maps.base _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) →
                      (∀ j (i : IZ) (β : D) ν z k, laur.presentation.coefficient z k (cf β ν (y (.inr (j, i)))) =
                        sign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                          (((maps.center j _ (basepoint inp)).val (β.val, k) (exponent ν)).coeff z) i.1) i.2) →
    let t := ∑ k, e (x (ι₀.symm k)) ⊗ₜ[ℂ] basisT k
    let u := ∑ i, e (y (.inl i)) ⊗ₜ[ℂ] basisX i
    let v (j : Fin (r - 1)) := ∑ i, e (y (.inr (j,i))) ⊗ₜ[ℂ] basisZ i
    let read (δ : R →ₗ[ℂ] R) (aT : Sing[Xt]) (aX : Sing[X]) (aZ : Sing[cn.1]) :=
      ∃ (w : ℤ) (q : (tower w).lim) (f : Λ × ℤ → (J →₀ ℕ) → Polynomial HT),
        FourierCoefficientReindex (fun l => la l.1) (maps.blowup w q).val f ∧
        (∀ p : ↥D × Bulk × ℕ × ℤ, tensorCoefficient (betti Xt).toLinearMap (C p.2.2.1 (p.1.val,p.2.2.2) (exponent p.2.1))
          ((TensorProduct.comm ℂ Sing[Xt] R).symm (up Xt φXtq uXt mXt δ aT t)) =
          (f (p.1.val,p.2.2.2) (exponent p.2.1)).coeff p.2.2.1) ∧
        (∀ p : ↥D × Bulk × ℕ × ℤ, tensorCoefficient (betti X).toLinearMap (C p.2.2.1 (p.1.val,p.2.2.2) (exponent p.2.1))
          ((TensorProduct.comm ℂ Sing[X] R).symm (up X φXq uX mX δ aX u)) =
          ((maps.base w q).val (p.1.val,p.2.2.2) (exponent p.2.1)).coeff p.2.2.1) ∧
        ∀ j, ∀ p : ↥D × Bulk × ℕ × ℤ, tensorCoefficient (betti cn.1).toLinearMap (C p.2.2.1 (p.1.val,p.2.2.2) (exponent p.2.1))
          ((TensorProduct.comm ℂ Sing[cn.1] R).symm (up cn.1 φZq (uZ j) (mZ j) δ aZ (v j))) =
          ((maps.center j w q).val (p.1.val,p.2.2.2) (exponent p.2.1)).coeff p.2.2.1
    (∀ n, read (ops.bulkDerivative n) 0 0 0) ∧
    ∀ ξ, read (ops.curveDerivation (χ ξ) (w4.2.2 ξ)) (κT ξ) (κX ξ) (κZ ξ) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
  refine fun cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt ω enum wtD data heq
    maps hmaps word hword => ?_
  intro basepoint gens topR hcoord ops gr _ _ U _ F₀ hact
  refine fun LX φXq eXq hφXq hunitXq LT φTq eTq hφTq hunitTq LZ φZq eZq hφZq hunitZq
    cX uX mX cT uT mT cZ uZ mZ hcX hcT hcZ hrX hrT hrZ huX huT huZ
    Rₐ e cf he inp x y rt rx rz => ?_
  with_reducible_and_instances
    have src := @finiteSlice_word_source_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword inp
    have bulkX := @finiteSlice_word_bulk_base_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LX φXq eXq hφXq hunitXq cX uX mX hcX hrX huX Rₐ e cf he inp y rx
    have bulkT := @finiteSlice_word_bulk_blowup_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LT φTq eTq hφTq hunitTq cT uT mT hcT hrT huT Rₐ e cf he inp x rt
    have bulkZ := @finiteSlice_word_bulk_center_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LZ φZq eZq hφZq hunitZq cZ uZ mZ hcZ hrZ huZ Rₐ e cf he inp y rz
    have divisorX := @finiteSlice_word_divisor_base_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LX φXq eXq hφXq hunitXq cX uX mX hcX hrX huX Rₐ e cf he inp y rx
    have divisorT := @finiteSlice_word_divisor_blowup_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LT φTq eTq hφTq hunitTq cT uT mT hcT hrT huT Rₐ e cf he inp x rt
    have divisorZ := @finiteSlice_word_divisor_center_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt
      ω enum wtD data heq maps hmaps word hword topR hcoord ops gr _ _ U _ F₀ hact
      LZ φZq eZq hφZq hunitZq cZ uZ mZ hcZ hrZ huZ Rₐ e cf he inp y rz
    constructor
    · intro n
      refine (src.1 (enum n)).elim fun w hw => hw.elim fun q hq => ?_
      refine (bulkT n w q hq.2.1).elim fun f hf => ?_
      exact ⟨w,q,f,hf.1,hf.2,bulkX n w q hq.1,bulkZ n w q hq.2.2⟩
    · intro ξ
      refine (src.2 ξ).elim fun ρ hρ => hρ.2.2.elim fun w hw => hw.elim fun q hq => ?_
      refine (divisorT ξ ρ hρ.1 hρ.2.1 w q hq.2.1).elim fun f hf => ?_
      exact ⟨w,q,f,hf.1,hf.2,divisorX ξ ρ hρ.1 hρ.2.1 w q hq.1,
        divisorZ ξ ρ hρ.1 hρ.2.1 w q hq.2.2⟩

end HodgeAtoms
