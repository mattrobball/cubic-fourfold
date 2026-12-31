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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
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
/-- Normalized divisor weight for `finiteSlice_word_source_derivatives`: for every divisor class there is a weight `dη` with the prescribed formula, ramification normalization, and Kronecker pairing values. -/
theorem finiteSlice_word_source_divisor_weights :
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
  let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let g₀ := masterDegenerationGeometryStandard g
  let w4 := divisorChild4Weights X I r hr codimension g₀ g
  let χ (ξ : Ξ₀) := (w4.1 ξ).comp lat.2.1.1.subtype
  let kir := equivariantRestrictionMaps g h cn.2.2.2.2.2.2.2.2.2.2.2.2 r hr
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
  let scale (l : Λ × ℤ) : Λ × ℤ := (l.1, stride * l.2)
    ∀ inp : K₀,
    let incl (l : Λ) : Λ × ℤ := (l,0)
    let qvar : Λ := (0, ![0,1,-1])
    let θ := bulk degree
    ∀ ξ : Ξ₀, ∃ dη : Λ × ℤ →+ ℂ,
      (∀ l : Λ × ℤ, dη l = w4.1 ξ l.1 + (l.2 : ℂ) * w4.2.2 ξ) ∧ dη (0, (s : ℤ)) = -dη (incl qvar) ∧
      ∀ β : borelGeneratedCurveSubgroup W[X.over, I],
              dη (incl (MasterCurveCoordinate.finAddEquiv _
                (masterCurveCoordinates X.over I r hr codimension g
                  (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X.over, I])
                    (borelGeneratedCurveSubgroup W[X.over, I])) β)))) =
                (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
                  (borelApproximation (ComplexPoint W[X.over, I]) 2) ℂ 2 ξ).hom
                  (integralToComplexHomology (borelApproximation (ComplexPoint W[X.over, I]) 2) 2
                    β.val) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn
    HX HT HC HZ toCenter φX φZ cSlice columnDegree column hcolDegL hcolDegR hcolValL hcolValR
    parity b one degree hb1 hbdeg P hP bXt hbXt ω enum dFun degD wtD data hdata Ralg Bbasis
    EvenIndex OddIndex Bulk exponent sign coeff chamber laurent chamberDegree laurentDegree Gsrc
    maps hmaps K₀ ι₀ βT deg tower embed wordFn hword basepoint Ξ₀ g₀ w4 χ kir ex la scale inp
    incl qvar θ
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  letI : AlgebraicGeometry.IsProjective (W[X.over, I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over, I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) :=
    complexPoint_continuousSMul W[X.over, I]
  letI : Module A H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  · intro ξ
    let dη : Λ × ℤ →+ ℂ :=
      { toFun := fun l => w4.1 ξ l.1 + (l.2 : ℂ) * w4.2.2 ξ
        map_zero' := by simp
        map_add' := by
          intro a₁ b₁
          have h1 : (a₁ + b₁).1 = a₁.1 + b₁.1 := rfl
          have h2 : (((a₁ + b₁).2 : ℤ) : ℂ) = ((a₁.2 : ℤ) : ℂ) + ((b₁.2 : ℤ) : ℂ) := by
            simp
          show w4.1 ξ (a₁ + b₁).1 + (((a₁ + b₁).2 : ℤ) : ℂ) * w4.2.2 ξ =
            (w4.1 ξ a₁.1 + ((a₁.2 : ℤ) : ℂ) * w4.2.2 ξ) +
              (w4.1 ξ b₁.1 + ((b₁.2 : ℤ) : ℂ) * w4.2.2 ξ)
          rw [h1, h2, map_add]
          ring }
    have hdη : ∀ l : Λ × ℤ, dη l = w4.1 ξ l.1 + (l.2 : ℂ) * w4.2.2 ξ := fun l => rfl
    have hη : ∀ β : borelGeneratedCurveSubgroup W[X.over, I],
        dη (incl (MasterCurveCoordinate.finAddEquiv _
          (masterCurveCoordinates X.over I r hr codimension g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X.over, I])
              (borelGeneratedCurveSubgroup W[X.over, I])) β)))) =
          (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (borelApproximation (ComplexPoint W[X.over, I]) 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation (ComplexPoint W[X.over, I]) 2) 2
              β.val) := by
      intro β
      have hξ := masterNumericalPairingKernel X.over I r hr codimension g ξ
      have hfst := divisorChild4Weights_fst X I r hr codimension g₀ g ξ
      have hmk := masterNumericalCharacter_mk W[X.over, I] ξ hξ β
      have hw4 : w4.1 ξ =
          (divisorChild4Weights X I r hr codimension g₀ g).1 ξ := rfl
      rw [hdη]
      show w4.1 ξ (MasterCurveCoordinate.finAddEquiv _
          (masterCurveCoordinates X.over I r hr codimension g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel
              (ComplexPoint W[X.over, I]) (borelGeneratedCurveSubgroup W[X.over, I])) β))) +
          ((0 : ℤ) : ℂ) * w4.2.2 ξ = _
      simp only [Int.cast_zero, zero_mul, add_zero]
      rw [hw4, hfst]
      show masterNumericalCharacter W[X.over, I] ξ
          (masterNumericalPairingKernel X.over I r hr codimension g ξ)
          ((masterCurveCoordinates X.over I r hr codimension g).symm
            ((MasterCurveCoordinate.finAddEquiv _).symm
              (MasterCurveCoordinate.finAddEquiv _
                (masterCurveCoordinates X.over I r hr codimension g
                  (QuotientAddGroup.mk' _ β))))) = _
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
        QuotientAddGroup.mk'_apply]
      exact hmk
    have hηq : dη (0, (s : ℤ)) = -dη (incl qvar) := by
      have hfst := divisorChild4Weights_fst X I r hr codimension g₀ g ξ
      have hchi := divisorChild4Weights_chi_w X I r hr codimension g₀ g ξ
      have hw : w4.2.2 ξ = w4.1 ξ (0, ![0, -1, 1]) / ((s : ℤ) : ℂ) := by
        have h2 := hchi.2
        rw [← hfst] at h2
        exact h2
      have hq : w4.1 ξ qvar = -w4.1 ξ (0, ![0, -1, 1]) := by
        have hqq : qvar = -(0, ![0, -1, 1]) := by
          show (0, ![0, 1, -1]) = -(0, ![0, -1, 1])
          refine Prod.ext ?_ ?_
          · simp
          · funext i
            fin_cases i <;> simp
        rw [hqq, map_neg]
      have hspos : 0 < s := ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
      have hs : ((s : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
      rw [hdη, hdη]
      show w4.1 ξ 0 + ((s : ℤ) : ℂ) * w4.2.2 ξ =
        -(w4.1 ξ qvar + ((0 : ℤ) : ℂ) * w4.2.2 ξ)
      simp only [map_zero, Int.cast_zero, zero_mul, add_zero, zero_add]
      rw [hw, hq, mul_div_cancel₀ _ hs, neg_neg]
    exact ⟨dη, hdη, hηq, hη⟩

end HodgeAtoms
