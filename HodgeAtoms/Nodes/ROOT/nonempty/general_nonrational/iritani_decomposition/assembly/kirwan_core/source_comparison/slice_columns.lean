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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.kirwan_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.single_degree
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

/-- The restricted columns are obtained by projecting the unique nonzero degree of each slice class. -/
theorem exists_kirwanSourceColumns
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (c : Fin N ×ₗ ℕ) => 2 - (frame.degree c.1 : ℤ) - 2 * (c.2 : ℤ)))
    (A₀ : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (B₀ : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C₀ : Fin (r - 1) → Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hcols : IritaniFiniteSliceComparisonColumns X I r hr codimension g ω h bX bZ
      hUnitX hUnitZ frame P A₀ B₀ C₀) :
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
    let bulk (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let Ct := lat.2.1.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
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
      g h bX bZ hUnitX hUnitZ
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let column : K → H := Sum.elim
      (fun i => DirectSum.of _ i.1 (c.1 i.1 i.2))
      (fun i => DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2))
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let coords := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) N frame.basis
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ D
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * du
    let G := masterFourierSourceFiltration X I r hr codimension g ω N frame.basis frame.degree
    ∃ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree bulk)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree bulk)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree bulk) r)
          (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
      CompletedFourierProjections X I r hr codimension g ω h N frame.basis frame.degree P maps ∧
            (∀ d v, ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω,
              let p (β : effectiveNumericalCurveClasses (W[X.over,I]).hom) (ν : J →₀ ℕ) :=
                if β = 0 ∧ ν = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ω N frame.basis frame.degree d p R ∧
                (word d v).val = masterShiftedFourierWord X I r hr codimension g ω 0 0 R) ∧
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
      ∀ j β n k,
      A₀ j β n k = finiteSliceRestrictionCoefficient parity coords (fun m => cT j β m k) n ∧
      B₀ j β n k = finiteSliceRestrictionCoefficient parity coords (fun m => cX j β m k) n ∧
      ∀ l, C₀ l j β n k =
        finiteSliceRestrictionCoefficient parity coords (fun m => cZ l j β m k) n := by
  intro F A H J bulk NX Λ lat D Ct s du IX IZ K Xt cn HX HT HC HZ toCenter φX φZ c
    columnDegree column parity coords
    chamber laurent chamberDegree laurentDegree G
  have hcols' := (iritaniFiniteSliceComparisonColumns_iff X I r hr codimension g ω h bX bZ
    hUnitX hUnitZ frame P A₀ B₀ C₀).mp hcols
  refine hcols'.elim fun maps h1 => h1.elim fun word h1 => ?_
  have hproj := h1.1
  have hword := h1.2.1
  have hval := h1.2.2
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
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have hs : ∀ j, (column j).support = {columnDegree j} := by
    rintro (i | i)
    · refine DirectSum.support_of (β := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) q))
        i.1 (c.1 i.1 i.2) ?_
      intro h0
      refine bXt.ne_zero (.inl i) ((hXl i).trans ?_)
      rw [h0, map_zero]
      exact (DirectSum.of (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Xt.over)) q)) i.1).map_zero
    · refine DirectSum.support_of (β := fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) q))
        (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2) ?_
      intro h0
      refine bXt.ne_zero (.inr i) ((hXr i).trans ?_)
      rw [h0, map_zero]
      exact (DirectSum.of (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Xt.over)) q)) (2 * i.2.1.val + i.1 + 2)).map_zero
  refine ⟨maps, word, hproj, hword, ?_⟩
  intro tower embed pt cT cX cZ j β n k
  let t := (β.val.1, ![β.val.2 0, β.val.2 1 - k / (s : ℤ), k / (s : ℤ)])
  have hv : A₀ j β n k = (if (s : ℤ) ∣ k then finiteSliceRestrictionCoefficient parity coords
      (fun m => ∑ q ∈ (column j).support,
        (maps.blowup q (embed q (word q (column j q)))).val (t, 0) m) n else 0) ∧
    B₀ j β n k = finiteSliceRestrictionCoefficient parity coords
      (fun m => ∑ q ∈ (column j).support,
        (maps.base q (embed q (word q (column j q)))).val (β.val, k) m) n ∧
    ∀ l, C₀ l j β n k = finiteSliceRestrictionCoefficient parity coords
      (fun m => ∑ q ∈ (column j).support,
        (maps.center l q (embed q (word q (column j q)))).val (β.val, k) m) n := hval j β n k
  rw [hs j] at hv
  simp only [Finset.sum_singleton] at hv
  refine ⟨hv.1.trans ?_, hv.2⟩
  by_cases hk : (s : ℤ) ∣ k
  · rw [ite_eq_left hk]
    refine congrArg (fun f => finiteSliceRestrictionCoefficient parity coords f n) (funext fun m => ?_)
    exact (ite_eq_left hk).symm
  · simp only [cT, ite_eq_right hk, finiteSliceRestrictionCoefficient_zero_family]

end HodgeAtoms
