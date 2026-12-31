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


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.target_of_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.chamber_columns
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of

/-!
The comparison of the three Fourier targets on every basis vector, over the completed ring with an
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

/-- Over the completed ring with an integral energy, the matrices `A` and `Φ` of the completed Fourier
projections on the geometric columns exist and are invertible, and each basis vector and its image
under `Φ * A⁻¹` are the coordinates of elements of the Laurent targets that correspond to each other
under the comparison of the three Fourier projections. -/
theorem exists_integral_sourceComparison :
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
    ∀ (φX : IX → HX) (φZ : IZ → HZ) (columnDegree : K → ℕ) (column : K → H),
      (∀ i, φX i = DirectSum.of _ i.1 (bX i.1 i.2)) →
      (∀ i, φZ i = DirectSum.of _ i.1 (bZ i.1 i.2)) →
      (∀ i, columnDegree (.inl i) = i.1) →
      (∀ l i, columnDegree (.inr (l, i)) = 2 * l.val + i.1 + 2) →
      (∀ i, column (.inl i) = DirectSum.of _ i.1 (c.1 i.1 i.2)) →
      (∀ l i, column (.inr (l, i)) = DirectSum.of _ (2 * l.val + i.1 + 2) (c.2.1 i.1 l i.2)) →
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
                let root : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ)
                let point (inp : K) : (tower (columnDegree inp)).lim :=
                  embed (columnDegree inp) (word (columnDegree inp) ((column inp) (columnDegree inp)))
                ∃ (A Φ : Module.End 𝓡 (K → 𝓡)), IsUnit A ∧ IsUnit Φ ∧
                  (∀ inp i (β : QW) ν z k, coeff₀ z k (coeff β ν (A (b𝓡 inp) i)) =
                    enumerationSign ν • βT.repr ((if root ∣ k then (maps.blowup _ (point inp)).val
                      ((β.val.1, ![β.val.2 0, β.val.2 1 - k / root, k / root]), 0) (exponent ν) else 0).coeff z) i) ∧
                  (∀ inp (i : IX) (β : QW) ν z k, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inl i))) =
                    enumerationSign ν • (bX i.1).repr
                      (((maps.base _ (point inp)).val (β.val, k) (exponent ν)).coeff z i.1) i.2) ∧
                  (∀ inp j (i : IZ) (β : QW) ν z k, coeff₀ z k (coeff β ν (Φ (b𝓡 inp) (.inr (j, i)))) =
                    enumerationSign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
                      (((maps.center j _ (point inp)).val (β.val, k) (exponent ν)).coeff z) i.1) i.2) ∧
                  (∀ inp i (β : QW) ν z k,
                    coeff₀ z k (coeff β ν (A (b𝓡 inp) i)) ≠ 0 ∨
                    coeff₀ z k (coeff β ν (Φ (b𝓡 inp) i)) ≠ 0 ∨
                    coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) i)) ≠ 0 →
                    bulkParity ν = (columnDegree inp : ZMod 2) + (columnDegree i : ZMod 2)) ∧
                  ∀ inp, ∃ (vT : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT) (vX : (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX)
                    (vZ : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC),
                    (∀ (β : QW) ν z k, (vT (β.val, k) (exponent ν)).coeff z =
                      enumerationSign ν • ∑ i : K, coeff₀ z k (coeff β ν (b𝓡 inp i)) • βT i) ∧
                    (∀ (β : QW) ν z k, (vX (β.val, k) (exponent ν)).coeff z =
                      enumerationSign ν • ∑ i : IX,
                        coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inl i))) • φX i) ∧
                    (∀ j (β : QW) ν z k, (vZ j (β.val, k) (exponent ν)).coeff z =
                      enumerationSign ν • ∑ i : IZ,
                        coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inr (j, i)))) • toCenter (φZ i)) ∧
                    LaurentFourierComparison maps (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1)) {l | laurent l}
                      laurentDegree weight (columnDegree inp) vT vX vZ := by
  intro X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ hUnitX hUnitZ N F H J NX Λ lat QW sub hsub
    curveDegree Xt cn HX HZ HT HC inclZ restrictZ toCenter c IX IZ K φX φZ columnDegree column
    hφX hφZ hcdl hcdr hcoll hcolr
    stride s du ζ a laur R₀ coeff₀ monomial₀
    frame one hone weight P hP chamber laurent chamberDegree laurentDegree G tower embed
    maps hmaps word hword enumeration d EvenIndex OddIndex Bulk exponent hexp
    enumerationSign bulkOrder
    bulkDegree bulkParity βT hβT ample hample energy henergy henergy0 henergyfin energyReal
    SuperPoly CurvePoly Raw data 𝓡 coeff b𝓡 root point
  obtain ⟨basisDegree, hbdl, hbdr⟩ : ∃ f : K → ℤ, (∀ i, f (.inl i) = i.1) ∧
      ∀ l i, f (.inr (l, i)) = i.1 :=
    ⟨Sum.elim (fun i => i.1) (fun x => x.2.1), fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨basisParity, hbp⟩ : ∃ f : K → ZMod 2, ∀ i, f i = basisDegree i := ⟨_, fun _ => rfl⟩
  have H0 := @exists_integral_forwardComparison X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ
    hUnitX hUnitZ N
  extract_lets -descend at H0
  have H01 := H0 sub hsub
  extract_lets -descend at H01
  have H02 := H01 φX φZ columnDegree column basisDegree basisParity hφX hφZ hcdl hcdr hcoll hcolr
    hbdl hbdr hbp
  extract_lets -descend at H02
  have H1 := H02 frame one hone
  extract_lets -descend at H1
  have H2 := H1 P hP
  extract_lets -descend at H2
  have H3 := H2 maps hmaps word hword enumeration
  extract_lets -descend at H3
  have H31 := H3 exponent hexp
  extract_lets -descend at H31
  have H4 := H31 βT hβT ample hample energy henergy henergy0 henergyfin
  extract_lets -descend at H4
  refine H4.elim fun grading h1 => h1.elim fun instG h1 =>
    h1.elim fun A h1 => h1.elim fun Φ h1 => ?_
  have hgr := h1.1
  have h2 := h1.2
  have h3 := h2.2.2.2
  have hhom := h3.2.2.1
  have hcmp := h3.2.2.2.1
  have hpar : ∀ i, basisParity i = (columnDegree i : ZMod 2) := by
    rintro (i | ⟨j,i⟩)
    · rw [hbp, hbdl, hcdl, Int.cast_natCast]
    · rw [hbp, hbdr, hcdr, Int.cast_natCast]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide,
        zero_mul, zero_add, add_zero]
  have hbmem (inp : K) : ∀ i, b𝓡 inp i ∈ grading
      ((columnDegree inp : ℤ) - (columnDegree i : ℤ), basisParity inp - basisParity i) := by
    intro i
    have hbi : b𝓡 inp i = if i = inp then 1 else 0 := by
      rw [Pi.basisFun_apply, Pi.single_apply]
    rw [hbi]
    split_ifs with hi
    · subst hi
      rw [sub_self, sub_self]
      exact SetLike.GradedOne.one_mem
    · exact zero_mem _
  refine ⟨A, Φ, h3.1, h3.2.1, h2.1, h2.2.1, h2.2.2.1, ?_, fun inp => ?_⟩
  · intro inp i β ν z k hne
    have hm : bulkParity ν = basisParity inp - basisParity i := by
      rcases hne with h | h | h
      · have hv := h3.2.2.2.2.1.map_mem (p := ((columnDegree inp : ℤ), basisParity inp))
          (x := b𝓡 inp) (fun j _ => hbmem inp j)
        rw [add_zero] at hv
        exact (((hgr _ _).mp (hv i (Set.mem_univ _))) β ν z k h).2
      · have hv := h3.2.2.2.2.2.map_mem (p := ((columnDegree inp : ℤ), basisParity inp))
          (x := b𝓡 inp) (fun j _ => hbmem inp j)
        rw [add_zero] at hv
        exact (((hgr _ _).mp (hv i (Set.mem_univ _))) β ν z k h).2
      · have hv := hhom.map_mem (p := ((columnDegree inp : ℤ), basisParity inp))
          (x := b𝓡 inp) (fun j _ => hbmem inp j)
        rw [add_zero] at hv
        exact (((hgr _ _).mp (hv i (Set.mem_univ _))) β ν z k h).2
    rw [hm, hpar, hpar]
    exact (show ∀ a b : ZMod 2, a - b = a + b by decide) _ _
  have hdu : du < 0 := exceptionalVariableDegree_neg (r : ℤ)
  have hθ : ∀ n, weight (enumeration n) = 2 - (d n : ℤ) := by
    intro n
    change (2 - (frame.degree (enumeration n).1 : ℤ) - 2 * (enumeration n).2 : ℤ) =
      2 - ((frame.degree (enumeration n).1 + 2 * (enumeration n).2 : ℕ) : ℤ)
    push_cast
    ring
  have hf := hbmem inp
  have hout := (hhom.map_mem (p := ((columnDegree inp : ℤ), basisParity inp)) (x := b𝓡 inp)
    (fun i _ => hf i))
  rw [add_zero] at hout
  have hT := exists_target_of_homogeneous_column (F := ComplexPoint Xt.over) laurent
    (fun x => lat.1.2.2.2 x) hdu weight (columnDegree inp) (Subtype.val : QW → Λ)
    Subtype.val_injective (fun β _ => β.2) enumeration hθ βT columnDegree (fun i => ⟨_, hβT i⟩)
    enumerationSign (fun i β ν z k => coeff₀ z k (coeff β ν (b𝓡 inp i)))
    (fun i β ν z k hne => (((hgr _ _).mp (hf i)) β ν z k hne).1)
  have hX := exists_target_of_homogeneous_column (F := ComplexPoint X.over) laurent
    (fun x => lat.1.2.2.2 x) hdu weight (columnDegree inp) (Subtype.val : QW → Λ)
    Subtype.val_injective (fun β _ => β.2) enumeration hθ φX (fun i => i.1) (fun i => ⟨_, hφX i⟩)
    enumerationSign
    (fun i β ν z k => coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inl i))))
    (fun i β ν z k hne => (((hgr _ _).mp (hout (.inl i) (Set.mem_univ _))) β ν z k hne).1.trans (by
      rw [hbdl]
      simp only [Sum.elim_inl, add_zero]))
  have hZ : ∀ j, ∃ v : fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree
      weight ((columnDegree inp : ℤ) - r), ∀ (β : QW) ν z k,
      (v.val (β.val, k) (exponent ν)).coeff z = enumerationSign ν • ∑ i : IZ,
        coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inr (j, i)))) • toCenter (φZ i) :=
    fun j => (exists_target_of_homogeneous_column (F := ComplexPoint cn.1.over) laurent
      (fun x => lat.1.2.2.2 x) hdu weight ((columnDegree inp : ℤ) - r) (Subtype.val : QW → Λ)
      Subtype.val_injective (fun β _ => β.2) enumeration hθ (fun i => toCenter (φZ i)) (fun i => i.1)
      (fun i => ⟨_, (congrArg toCenter (hφZ i)).trans
        (masterBorelSupportGysin_ordinaryCohomologyPullback_of _ _ _)⟩) enumerationSign
      (fun i β ν z k => coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inr (j, i)))))
      (fun i β ν z k hne =>
        (((hgr _ _).mp (hout (.inr (j, i)) (Set.mem_univ _))) β ν z k hne).1.trans (by
          rw [hbdr]
          simp only [Sum.elim_inr]
          ring))).imp fun v hv β ν z k =>
      (congrArg (fun m => (v.val (β.val, k) m).coeff z)
        ((hexp ν).trans (by first | rfl | congr!))).trans (hv β ν z k)
  have hT1 : ∃ v : fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J laurent laurentDegree
      weight (columnDegree inp), ∀ (β : QW) ν z k, (v.val (β.val, k) (exponent ν)).coeff z =
        enumerationSign ν • ∑ i : K, coeff₀ z k (coeff β ν (b𝓡 inp i)) • βT i :=
    hT.imp fun v hv β ν z k => (congrArg (fun m => (v.val (β.val, k) m).coeff z)
      ((hexp ν).trans (by first | rfl | congr!))).trans (hv β ν z k)
  have hX1 : ∃ v : fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree
      weight (columnDegree inp), ∀ (β : QW) ν z k, (v.val (β.val, k) (exponent ν)).coeff z =
        enumerationSign ν • ∑ i : IX,
          coeff₀ z k (coeff β ν ((Φ * Ring.inverse A) (b𝓡 inp) (.inl i))) • φX i :=
    hX.imp fun v hv β ν z k => (congrArg (fun m => (v.val (β.val, k) m).coeff z)
      ((hexp ν).trans (by first | rfl | congr!))).trans (hv β ν z k)
  refine hT1.elim fun vT hvT => hX1.elim fun vX hvX => (Classical.skolem.mp hZ).elim fun vZ hvZ => ?_
  exact ⟨vT.val, vX.val, fun j => (vZ j).val, hvT, hvX, hvZ,
    (hcmp _ _ _ _ (fun i _ => hf i) hout vT vX vZ hvT hvX hvZ) rfl⟩

end HodgeAtoms
