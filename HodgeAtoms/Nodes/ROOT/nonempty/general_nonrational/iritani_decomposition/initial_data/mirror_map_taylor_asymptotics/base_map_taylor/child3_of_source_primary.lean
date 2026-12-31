module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3_reduction
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Hironaka.Manifold.DisjointUnion.Defs
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Sum.Interval
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Assembly of the base `𝔮⁻¹`-coefficient of the actual mirror map from its source-primary
value: once the source primary at the inverse Novikov exponent `(0, ![0, -1, 1])` and the empty
bulk monomial is the exceptional-center class `[Z] = ι_*1` (as given by
`source_primary_neg_q_eq_zClass_of_regularValue` from the regular Kirwan-value mode), the same
equals the asserted coefficient of `t₀(ϑ)`. -/
theorem baseMapTaylor_child3_of_sourcePrimaryValue
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (nZ nX : ℕ) (hDim : nX = nZ + r)
    [SmoothOfRelativeDimension nX X.over.hom]
    [SmoothOfRelativeDimension nZ (Z[X.over,I]).hom]
    [T2Space (ComplexPoint X.over)]
    [T2Space (ComplexPoint Z[X.over,I])]
    [CompactSpace (ComplexPoint X.over)]
    [CompactSpace (ComplexPoint Z[X.over,I])]
    (N : ℕ) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let orientedZ := complexChartTauOrientation nZ (ComplexPoint Z[X.over,I])
    letI := orientedZ.choose
    let oZ := orientedZ.choose_spec.choose
    let orientedX := complexChartTauOrientation nX (ComplexPoint X.over)
    letI := orientedX.choose
    let oX := orientedX.choose_spec.choose
    let ιOver : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
    let jTop : TopCat.of (ComplexPoint Z[X.over,I]) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap ιOver)
    let unitZ : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) 0 :=
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I]))
    let pushZ : Hℂ (TopCat.of (ComplexPoint X.over)) (2 * r) :=
      bettiOrientedGysinPushforward ℂ (2 * nZ) (2 * nX) (ComplexPoint Z[X.over,I])
        (ComplexPoint X.over) oZ oX jTop 0 (2 * r) (by omega) unitZ
    let zClass : HX :=
      DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) q) (2 * r) pushZ
    ∀ (frame : MasterEquivariantFrame X I g N) (one : Fin N),
      frame.basis one = 1 →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk frame.degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P →
        (∀ t₀ : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg),
          IsBaseMapTaylorSpecialization X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P t₀ →
          P.source.primary ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) 0 = zClass) →
        ∀ t₀ : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg),
          IsBaseMapTaylorSpecialization X I r hr codimension g h bX bZ hUnitX hUnitZ N frame P t₀ →
          TensorProduct.rid ℂ HX
            ((ExteriorAlgebra.algebraMapInv (R := ℂ) (M := OddIdx →₀ ℂ)).toLinearMap.lTensor HX
              (superPolySeriesCoeffMap ℂ HX wSlice 1 0 t₀)) = zClass := by
  dsimp only
  intro frame one hframe P hP hR t₀ hspec
  have hQ : (-(1 : ℤ)) • qExponent N₁[X.over] =
      ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change (-(1 : ℤ)) • (0 : N₁[X.over]) = 0
      rw [smul_zero]
    · fin_cases i <;> simp [qExponent]
  rw [baseMapTaylor_eval_qInv_eq_source_primary X I r hr codimension g h bX bZ hUnitX hUnitZ N
    frame one hframe P hP t₀ hspec, hQ]
  exact hR t₀ hspec

end HodgeAtoms

