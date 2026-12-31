module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_isometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.integral_source_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.kirwan_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.reindex
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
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

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections
attribute [local irreducible] actualSliceFamily equivariantCurveLattice
attribute [local irreducible] masterCenterNormalData

/-- The comparison map over the full coefficient ring, together with its values on the columns of
the finite slice before the bulk variables are restricted. -/
theorem exists_kirwanSourceComparison
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (c : Fin N ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (enum : {n : ℕ // 0 < n} ≃ Fin N ×ₗ ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    let bulk (j : J) : ℤ := 2 - (frame.degree j.1 : ℤ) - 2 * j.2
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
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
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
      g h bX bZ hUnitX hUnitZ
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let column : K → H := Sum.elim
      (fun i => DirectSum.of _ i.1 (c.1 i.1 i.2))
      (fun i => DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2))
    let enumeration : {n : ℕ // 0 < n} ≃ J := enum
    let d (n : {n : ℕ // 0 < n}) : ℕ := frame.degree (enumeration n).1 + 2 * (enumeration n).2
    let source := blowupTargetCompletion ℂ X.over I r hr codimension _ g ω d
    let data := source.2.2.2
    let R := coneBulkCompletedAlgebra data
    let B := Pi.basisFun R K
    let EvenIndex := {n : {n : ℕ // 0 < n} // Even (d n)}
    let OddIndex := {n : {n : ℕ // 0 < n} // Odd (d n)}
    let Bulk := (EvenIndex →₀ ℕ) × Finset OddIndex
    let exponent (ν : Bulk) : J →₀ ℕ :=
      ν.1.sum (fun n m => Finsupp.single (enumeration n.val) m) + ∑ n ∈ ν.2, Finsupp.single (enumeration n.val) 1
    let sign (ν : Bulk) : ℤ :=
      let word := (ν.2.sort).map (fun n => enum n.val)
      bulkKoszulSign bulk word.get
    let coeff (x : R) (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) : ℂ :=
      laur.presentation.coefficient z k (coneBulkCoefficient data β ν x)
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ D
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
    let G := masterFourierSourceFiltration X I r hr codimension g ω N frame.basis frame.degree
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree bulk)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree bulk)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree bulk) r)
          (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
      CompletedFourierProjections X I r hr codimension g ω h N frame.basis frame.degree P maps →
            (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
              let p (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
                if β = 0 ∧ ν = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ω N frame.basis frame.degree d p R ∧
                (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) →
      let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
        TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let embed (w : ℤ) : G.1 w →ₗ[ℂ] (tower w).lim :=
        TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      let pt (j : K) : (tower (columnDegree j)).lim :=
        embed (columnDegree j) (word (columnDegree j) ((column j) (columnDegree j)))
      let cT : K → D → (J →₀ ℕ) → ℤ → Polynomial HT := fun j β m k =>
        if (s : ℤ) ∣ k then (maps.blowup _ (pt j)).val
          ((β.val.1, ![β.val.2 0, β.val.2 1 - k / (s : ℤ), k / (s : ℤ)]), 0) m else 0
      let cX : K → D → (J →₀ ℕ) → ℤ → Polynomial HX := fun j β m k =>
        (maps.base _ (pt j)).val (β.val, k) m
      let cZ : Fin (r - 1) → K → D → (J →₀ ℕ) → ℤ → Polynomial HC := fun l j β m k =>
        (maps.center l _ (pt j)).val (β.val, k) m
      ∃ (Ψ : (K → R) ≃ₗ[R] (K → R)) (a φ : K → K → R),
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
              laurentDegree bulk (columnDegree inp) vT vX vZ) ∧
      (∀ j i β ν z k, coeff (a j i) β ν z k =
        sign ν • bXt.repr ((cT j β (exponent ν) k).coeff z) i) ∧
      (∀ j (i : IX) β ν z k, coeff (φ j (.inl i)) β ν z k =
        sign ν • (bX i.1).repr (((cX j β (exponent ν) k).coeff z) i.1) i.2) ∧
      (∀ j l (i : IZ) β ν z k, coeff (φ j (.inr ⟨i.1, (l, i.2)⟩)) β ν z k =
        sign ν • (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((cZ l j β (exponent ν) k).coeff z)) i.1) i.2) ∧
      (∀ j, Ψ (a j) = φ j) ∧
      ∀ j i β ν z k, coeff (a j i) β ν z k ≠ 0 ∨ coeff (φ j i) β ν z k ≠ 0 ∨
        coeff (Ψ (B j) i) β ν z k ≠ 0 →
          (ν.2.card : ZMod 2) = (columnDegree j : ZMod 2) + (columnDegree i : ZMod 2) := by
  intro F A H J bulk NX Λ lat D Ct s sub du laur IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column enumeration d source data R B EvenIndex OddIndex Bulk exponent sign coeff
    chamber laurent chamberDegree laurentDegree G maps word hproj hword tower embed pt cT cX cZ
  obtain ⟨ample, hample, energy, henergy, hen0, henfin⟩ :=
    exists_master_integralEnergy X I r hr codimension g
  let K₀ := IX ⊕ (Fin (r - 1) × IZ)
  let ι₀ : K₀ ≃ K := Equiv.sumCongr (Equiv.refl _)
    { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
      invFun := fun q => (q.2.1, ⟨q.1, q.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hXl : ∀ i : IX, bXt (.inl i) = DirectSum.of _ i.1
      (ConcreteCategory.hom (kirwanMapXTilde h i.1) (c.1 i.1 i.2)) := by
    intro i
    have hk := finiteSliceKirwanClasses_inl X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i
    dsimp only at hk
    exact (hXt (.inl i)).trans hk
  have hXr : ∀ i : Σ q, Fin (r - 1) × ιZ q, bXt (.inr i) = DirectSum.of _ (2 * i.2.1.val + i.1 + 2)
      (ConcreteCategory.hom (kirwanMapXTilde h (2 * i.2.1.val + i.1 + 2)) (c.2.1 i.1 i.2.1 i.2.2)) := by
    intro i
    have hk := finiteSliceKirwanClasses_inr X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i
    dsimp only at hk
    exact (hXt (.inr i)).trans hk
  have hXl' : ∀ i : IX, bXt (.inl i) = DirectSum.of _ i.1
      (ConcreteCategory.hom (kirwanMapXTilde h i.1)
        ((DirectSum.of _ i.1 (c.1 i.1 i.2) : H) i.1)) := by
    intro i
    rw [DirectSum.of_eq_same]
    exact hXl i
  have hXr' : ∀ i : Σ q, Fin (r - 1) × ιZ q,
      bXt (.inr i) = DirectSum.of _ (2 * i.2.1.val + i.1 + 2)
      (ConcreteCategory.hom (kirwanMapXTilde h (2 * i.2.1.val + i.1 + 2))
        ((DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2) : H)
          (2 * i.2.1.val + i.1 + 2))) := by
    intro i
    rw [DirectSum.of_eq_same]
    exact hXr i
  have H0 := @exists_integral_sourceComparison X I _ _ r hr codimension g ω h ιX ιZ _ _ bX bZ
    hUnitX hUnitZ N
  extract_lets -descend at H0
  let curveDeg : D →+ ℤ := lat.1.2.2.2.comp D.subtype
  have H01 := H0 sub rfl
  extract_lets -descend at H01
  let carrier₀ := laur.carrier
  have H02 := H01 φX (fun i => DirectSum.of _ i.1 (bZ i.1 i.2)) (fun i => columnDegree (ι₀ i))
    (fun i => column (ι₀ i)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
  extract_lets -descend at H02
  have H1 := H02 frame one hOne
  extract_lets -descend at H1
  have H2 := H1 P hP
  extract_lets -descend at H2
  have H3 := H2 maps hproj word hword enumeration
  extract_lets -descend at H3
  have H31 := H3 exponent (fun _ => rfl)
  extract_lets -descend at H31
  let energyReal : D →+ ℝ := (Nat.castAddMonoidHom ℝ).comp energy
  have H4 := H31 (bXt.reindex ι₀.symm) (by
      rintro (i | ⟨l, i⟩)
      · exact (Module.Basis.reindex_apply _ _ _).trans (hXl' i)
      · exact (Module.Basis.reindex_apply _ _ _).trans (hXr' ⟨i.1, (l, i.2)⟩))
    ample hample energy henergy hen0 henfin
  extract_lets -descend at H4
  rename_i R₀ cf₀ _ root₀ point₀
  refine H4.elim fun A₁ h2 => h2.elim fun Φ h2 => ?_
  have hUA := h2.1
  have hUΦ := h2.2.1
  have hA := h2.2.2.1
  have hΦX := h2.2.2.2.1
  have hΦZ := h2.2.2.2.2.1
  have hpar := h2.2.2.2.2.2.1
  have hinp := h2.2.2.2.2.2.2
  have hw : ∃ e : R₀ ≃ₐ[ℂ] R, ∀ (β : D) (ν : Bulk) x,
      coneBulkCoefficient data β ν (e x) = cf₀ β ν x := by
    have hw₀ := exists_blowupTarget_weightChange X I r hr codimension g ω d energy henfin
    with_reducible exact hw₀
  refine hw.elim fun e he => ?_
  let cfA (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (x : R₀) := laur.presentation.coefficient z k (cf₀ β ν x)
  let cfB (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (x : R) := coeff x β ν z k
  have heq : ∀ β ν z k x, cfB β ν z k (e x) = cfA β ν z k x :=
    fun β ν z k x => congrArg (laur.presentation.coefficient z k) (he β ν x)
  let TP := (Λ × ℤ) → (J →₀ ℕ) → Polynomial HT
  let XP := (Λ × ℤ) → (J →₀ ℕ) → Polynomial HX
  let ZP := Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial HC
  have ht := @exists_reindexed_sourceComparison ↥R₀ ↥R K ↥D Bulk IX IZ (Fin (r - 1))
    _ _ _ _ _ _ _ _ _ _ HT HX HC _ _ _ _ _ _ TP XP ZP
    e.toRingEquiv ι₀ Sum.inl (fun l i => .inr ⟨i.1, (l, i.2)⟩)
    (fun _ => rfl) (fun _ _ => rfl) cfA cfB (fun β ν z k x =>
      (congrArg (cfB β ν z k) (congrFun (AlgEquiv.coe_toRingEquiv e) x)).trans (heq β ν z k x))
    bXt φX φZ sign
    (fun j β ν z k => (cT j β (exponent ν) k).coeff z)
    (fun j i β ν z k => (bX i.1).repr (((cX j β (exponent ν) k).coeff z) i.1) i.2)
    (fun j l i β ν z k => (bZ i.1).repr
      ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        ((cZ l j β (exponent ν) k).coeff z)) i.1) i.2)
    (fun vT β ν z k => (vT (β.val, k) (exponent ν)).coeff z)
    (fun vX β ν z k => (vX (β.val, k) (exponent ν)).coeff z)
    (fun vZ j β ν z k => (vZ j (β.val, k) (exponent ν)).coeff z)
    (fun inp vT vX vZ => LaurentFourierComparison maps
      (fun l : Λ × ℤ => (sub.1 l.1, sub.2 l.1)) {l | laurent l}
      laurentDegree bulk (columnDegree inp) vT vX vZ)
    (fun j i ν => (ν.2.card : ZMod 2) = (columnDegree j : ZMod 2) + (columnDegree i : ZMod 2))
    (by with_reducible exact A₁) (by with_reducible exact Φ)
    (by with_reducible exact hUA) (by with_reducible exact hUΦ)
  -- Present the three column formulas with the same explicit source word on both sides.
  dsimp only [cT, cX, cZ, pt] at ht
  dsimp only [point₀, root₀, s] at hA hΦX hΦZ
  have hfin := ht (by with_reducible exact hA) (by with_reducible exact hΦX)
    (by with_reducible exact hΦZ) (by with_reducible exact hpar) (by with_reducible exact hinp)
  with_reducible exact hfin

end HodgeAtoms
