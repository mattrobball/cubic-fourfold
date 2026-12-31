module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.leibniz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.parity_refl
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis degreewiseBulkCoordinateCompletion
attribute [local irreducible] equivariantCurveLattice masterFourierSourceFiltration
/-- On a homogeneous word frame, differentiation of the integral comparison graph
gives regular connection columns in every chart. -/
theorem finiteSlice_frame_connection :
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
                    (∃ (e : 𝓡 ≃ₐ[ℂ] R) (A₁ Φ : Module.End 𝓡 (K₀ → 𝓡))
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
                        (Φ * Ring.inverse A₁) x = y) →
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
                      finiteSliceMasterColumns X I r hr codimension g h bX bZ bXt degree P R gr U F₀
                        sourceGenerators.1 sourceGenerators.2.1 sourceGenerators.2.2.1
                        sourceGenerators.2.2.2 d ops
                        (productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) (fun β : D => β.val) enum.symm)
                        (fun i k => Ψ (B k) (Sum.inl i))
                        (fun j i k => Ψ (B k) (Sum.inr ⟨i.1, (j, i.2)⟩)) := by
  intro X I _ _ r hr codimension g h ιX ιZ bX bZ hUnitX hUnitZ N _ _ instK orderK
    F A H J bulk NX Λ lat D Ct s sub stride du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    cd col hcl hcr hvl hvr parity b one degree hb1 hbdeg P hP bXt hbXt ω enum d degD wtD data heq
    R B EvenIndex OddIndex Bulk exponent sign coeff chamber laurent chamberDegree laurentDegree G
    maps hmaps Ψ K₀ ι₀ βT deg tower embed word hword point energy henfin energyReal data₀
    SuperPoly CurvePoly Raw R₀ cf₀ b₀ root coeff₀ hgraph gens topR hcoord ops gr _ _ U _ F₀ hact
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  have hdu : du < 0 := by dsimp only [du]; split <;> norm_num
  with_reducible_and_instances
    let z : R := gens.1
    let C := productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) (fun β : D => β.val) enum.symm
    have hp := LaurentConeBulkOperators.parity_eq_sign_refl du hdu laur degD wtD data topR z
      gens.2.1 gens.2.2.1 gens.2.2.2 hcoord ops gr U F₀ hact
    refine (finiteSliceMasterColumns_iff X I r hr codimension g h bX bZ bXt degree P R gr U F₀
      z gens.2.1 gens.2.2.1 gens.2.2.2 d ops C (fun i k => Ψ (B k) (Sum.inl i))
      (fun j i k => Ψ (B k) (Sum.inr ⟨i.1, (j, i.2)⟩))).mpr ?_
    intro NX' Λ' lat' D' IX' IZ' Xt' cn' Ξ basisX basisZ basisT g₀ w4 χ kir betti κX κT κZ
      ex s' stride' sub' la scale shift curve reg pointq up
      LX φXq eXq hφXq hunitXq LT φTq eTq hφTq hunitTq LZ φZq eZq hφZq hunitZq
      cX uX mX cT uT mT cZ uZ mZ hcX hcT hcZ hrX hrT hrZ huX huT huZ cols
    refine hgraph.elim fun e hh => ?_
    refine hh.elim fun M hh => ?_
    refine hh.elim fun N₀ hh => ?_
    refine hh.elim fun BX hh => ?_
    refine hh.elim fun BZ hyp => ?_
    have hM := hyp.1
    have bx := hyp.2.1
    have bz := hyp.2.2.1
    have he := hyp.2.2.2.1
    have rt := hyp.2.2.2.2.1
    have rx := hyp.2.2.2.2.2.1
    have rz := hyp.2.2.2.2.2.2.1
    have hψ := hyp.2.2.2.2.2.2.2.1
    have graph := hyp.2.2.2.2.2.2.2.2
    have ht := finiteSlice_cochain_bases Xt
    have hx := finiteSlice_cochain_bases X
    have hz := finiteSlice_cochain_bases cn.1
    have hbt : ∀ i, betti Xt (basisT i) = bXt i := fun i => ht.1 (bXt i)
    have hbx : ∀ i, betti X (basisX i) = BX i :=
      fun i => (hx.2.1 _ _).trans (bx i).symm
    have hbz : ∀ i, betti cn.1 (basisZ i) = BZ i := by
      intro i
      refine Eq.trans ?_ (bz i).symm
      exact (hz.2.1 _ _).trans (masterBorelSupportGysin_ordinaryCohomologyPullback_of
        (Point.continuousMap cn.2.1.hom) i.1 (bZ i.1 i.2)).symm
    have hθ : ∀ j, bulk degree j = 2 - (d (enum.symm j) : ℤ) := by
      intro j
      simp only [bulk, d, Equiv.apply_symm_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    let W := ↥D × Bulk × ℕ × ℤ
    let loc (p : W) := (p.1.val, p.2.2.2)
    let idx (p : W) := exponent p.2.1
    let nn (p : W) := p.2.2.1
    let cc (p : W) := C (nn p) (loc p) (idx p)
    let aa (p : W) (x : R₀) := coeff₀ (nn p) p.2.2.2 (cf₀ p.1 p.2.1 x)
    have hcc (p : W) (x : R₀) : cc p (e x) = sign p.2.1 • aa p x := by
      exact finiteSlice_signed_identity_product laur data (fun β : D => β.val) enum
        Subtype.val_injective (bulk degree) hθ p.1 p.2.1 (nn p) p.2.2.2 (e x) _ (he _ _ x)
    have hd : laurentDegree 0 = 0 := by simp [laurentDegree]
    let ψ (i : K₀) (k : K) := Ψ (B k) (ι₀ i)
    have wd₀ := @finiteSlice_word_derivatives X I _ _ r hr codimension g h ιX ιZ bX bZ
      hUnitX hUnitZ N _ _ instK orderK
    extract_lets +merge +useContext -descend at wd₀
    have wd₁ := wd₀ cd col hcl hcr hvl hvr b one degree hb1 hbdeg P hP bXt hbXt ω enum
    extract_lets +merge +useContext -descend at wd₁
    have wd₂ := wd₁ wtD data heq
    extract_lets +merge +useContext -descend at wd₂
    have wd₃ := wd₂ maps hmaps
    extract_lets +merge +useContext -descend at wd₃
    have wd₄ := wd₃ word hword
    have wd₅ := @wd₄ hcoord ops gr _ _ U _ F₀ hact
    have wd := wd₅ LX φXq eXq hφXq hunitXq LT φTq eTq hφTq hunitTq LZ φZq eZq hφZq hunitZq
      cX uX mX cT uT mT cZ uZ mZ hcX hcT hcZ hrX hrT hrZ huX huT huZ
      ↥R₀ (⇑e) (fun β ν => ⇑(cf₀ β ν)) he
    have rd (i : K₀) := wd i (M (b₀ i)) (N₀ (b₀ i)) (rt i) (rx i) (rz i)
    have result := finiteSlice_regular_cochain_columns Xt X cn.1 chamber laurent chamberDegree laurentDegree
      (bulk degree) (fun l => (sub.1 l.1, sub.2 l.1)) D.zero_mem hd maps R e ι₀ bXt BX BZ
      loc idx nn aa cc (fun p => sign p.2.1) hcc (betti Xt) (betti X) (betti cn.1)
      basisT basisX basisZ hbt hbx hbz M N₀ hM ψ hψ (by
        intro x y w f g' h' hr ut ux uz
        refine graph x y w f g' h' hr (fun β ν n k => ut (β,ν,n,k)) ?_ ?_
        · intro β ν n k
          simpa only [bx] using ux (β,ν,n,k)
        · intro j β ν n k
          simpa only [bz] using uz j (β,ν,n,k))
      d gr U F₀ ops hp κT κX κZ χ w4.2.2
      LX φXq eXq hφXq hunitXq LT φTq eTq hφTq hunitTq LZ φZq eZq hφZq hunitZq
      cX uX mX cT uT mT cZ uZ mZ
      hrX.1 (fun ξ => hx.2.2 φXq eXq hφXq _)
      hrT.1 (fun ξ => ht.2.2 φTq eTq hφTq _)
      (fun j => (hrZ j).1) (fun ξ => hz.2.2 φZq eZq hφZq _) rd
  exact result

end HodgeAtoms
