module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_basis_independent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_reindex
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.pole_submonoid
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.target_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.source_primary_class_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.chamber_support
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

theorem comparison_finiteness_fin
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    -- the coordinates of the points of the base and of the center branches
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY := if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    let τZ (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, j, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j) else 0)
    -- the comparison in families: the bulk monomial is to the left of the class
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX) (vZ : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ),
    (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
    (∀ t j l m n, (vZ t j l m).coeff n = ∑ i : IZ, entry (.inr ⟨i.1, t, i.2⟩) j i.1 l m n • φZ i) →
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let imageX (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HX :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vX i (l - s.1) (m - s.2)
    let imageZ (t : Fin (r - 1)) (w : L → (K →₀ ℕ) → Polynomial HY) (l : L) (m : K →₀ ℕ) : Polynomial HZ :=
      ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
        ∑ i, bXt.repr ((w s.1 s.2).coeff 0) i • vZ t i (l - s.1) (m - s.2)
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := ((d.val, 0), 0)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    (
    ∀ (i : K) (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
          (((U i).coeff d).coeff n).coeff k ≠ 0 →
          ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
             - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
               (fun i : Σ q, ιX q => (i.1 : ℤ))
               (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
             = 2 - deg i)
        ) →
        (
    ∀ k : ℤ, k ≤ 0 →
          τX (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0
        ) →
        (
    ∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 →
          τZ t (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0
        ) →
        (
    ∀ (j : K) (l : L) (m : K →₀ ℕ),
          {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
            List (L × (K →₀ ℕ)) |
            (unitColumn j s.2.1.1 s.2.1.2 ≠ 0) ∧
            (∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0) ∧
            (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite
        ) ∧
        (
    ∀ (j : K) (l : L) (m : K →₀ ℕ),
          {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) ×
            List (L × (K →₀ ℕ)) |
            (vX j s.2.1.1 s.2.1.2 ≠ 0) ∧
            (∀ y ∈ s.2.2, τX y.1 y.2 ≠ 0) ∧
            (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite
        ) ∧
        (
    ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ),
          {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) ×
            List (L × (K →₀ ℕ)) |
            (vZ t j s.2.1.1 s.2.1.2 ≠ 0) ∧
            (∀ y ∈ s.2.2, τZ t y.1 y.2 ≠ 0) ∧
            (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite
        ) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ
  intro hU0 hτX_origin hτZ_origin
  classical
  have hcoefW_low : ∀ (a b : K) (d : ↥Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low, ∀ z : ℤ, coefW (ΨW a b) d m k z = 0 := by
    intro a b d m
    let Ls : LaurentSeries (LaurentPolynomial ℂ) := ((ΨW a b).coeff d).coeff m
    have hlow : ∃ lo : ℤ, ∀ k < lo, Ls.coeff k = 0 := by
      by_cases hs : Ls.support.Nonempty
      · refine ⟨(HahnSeries.isWF_support Ls).min hs, fun k hk => ?_⟩
        by_contra hne
        have hmem : k ∈ Ls.support := (HahnSeries.mem_support Ls k).mpr hne
        exact (not_lt_of_ge ((HahnSeries.isWF_support Ls).min_le hs hmem)) hk
      · refine ⟨0, fun k hk => ?_⟩
        have hnot : k ∉ Ls.support := by
          rw [Set.not_nonempty_iff_eq_empty.mp hs]
          exact Set.notMem_empty k
        by_contra hne
        exact hnot ((HahnSeries.mem_support Ls k).mpr hne)
    obtain ⟨lo, hlo⟩ := hlow
    refine ⟨lo, fun k hk z => ?_⟩
    have hz : Ls.coeff k = 0 := hlo k hk
    change (Ls.coeff k).coeff z = 0
    rw [hz]
    simp
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hstride_pos_nat : 0 < stride := by
    by_cases h : Even r <;> simp [stride, h]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have hstride_cases : stride = 1 ∨ stride = 2 := by
    by_cases h : Even r <;> simp [stride, h]
  have hρexists : ∃ ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ,
      (∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m)) ∧
      ∀ B : ℝ,
        {p : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) | p.1 ∈ Wdeg ∧ ρ p ≤ B}.Finite := by
    classical
    obtain ⟨E, hEapply, hEnonneg, hEfin, hEexc⟩ :=
      masterEffectiveEnergy_exists_extension X.over I r hr codimension
        ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
    let bulkWeight : (K →₀ ℕ) →+ ℝ :=
      { toFun := fun m => ((Finsupp.degree m : ℕ) : ℝ)
        map_zero' := by simp
        map_add' := fun m n => by
          change ((Finsupp.degree (m + n) : ℕ) : ℝ) =
            ((Finsupp.degree m : ℕ) : ℝ) + ((Finsupp.degree n : ℕ) : ℝ)
          rw [show (Finsupp.degree (m + n) : ℕ) = Finsupp.degree m + Finsupp.degree n from
            map_add (Finsupp.degree : (K →₀ ℕ) →+ ℕ) m n, Nat.cast_add] }
    let ρ : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) →+ ℝ :=
      { toFun := fun p => E p.1 + bulkWeight p.2
        map_zero' := by simp
        map_add' := fun p q => by
          change E (p.1 + q.1) + bulkWeight (p.2 + q.2) =
            (E p.1 + bulkWeight p.2) + (E q.1 + bulkWeight q.2)
          rw [map_add, map_add]
          ring }
    have hEpos_of_ne : ∀ l, l ∈ Wdeg → l ≠ 0 → 0 < E l := by
      intro l hl hl0
      change 0 < E (⟨l, hl⟩ : ↥Wdeg).val
      rw [hEapply ⟨l, hl⟩]
      exact he_pos.1 ⟨l, hl⟩ (by
        intro h
        exact hl0 (by simpa using congrArg Subtype.val h))
    have hρpos : ∀ l m, l ∈ Wdeg → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m) := by
      intro l m hl hne
      have hdeg_nn : 0 ≤ bulkWeight m := by
        change (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ)
        exact Nat.cast_nonneg _
      have hdeg_pos : m ≠ 0 → 0 < bulkWeight m := by
        intro hm
        have hdpos : 0 < (Finsupp.degree m : ℕ) :=
          Nat.pos_of_ne_zero fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
        change (0 : ℝ) < ((Finsupp.degree m : ℕ) : ℝ)
        exact_mod_cast hdpos
      change 0 < E l + bulkWeight m
      by_cases hl0 : l = 0
      · have hm0 : m ≠ 0 := by
          rcases hne with h | h
          · exact absurd hl0 h
          · exact h
        have hEzero : E l = 0 := by rw [hl0, map_zero]
        have hb := hdeg_pos hm0
        linarith
      · have hEp := hEpos_of_ne l hl hl0
        linarith
    have hsumFin : ∀ N : ℕ, {m : K →₀ ℕ | (Finsupp.degree m : ℕ) ≤ N}.Finite := by
      intro N
      have himg : {m : K →₀ ℕ | (Finsupp.degree m : ℕ) ≤ N} =
          Finsupp.equivFunOnFinite.symm '' {c : K → ℕ | ∑ a, c a ≤ N} := by
        ext m
        constructor
        · intro hm
          refine ⟨Finsupp.equivFunOnFinite m, ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
          have hsum := Finsupp.equivFunOnFinite_symm_sum (Finsupp.equivFunOnFinite m)
          rw [Finsupp.equivFunOnFinite.symm_apply_apply] at hsum
          have hdegsum : (Finsupp.degree m : ℕ) = m.sum (fun _ n => n) := by
            simp [Finsupp.degree_apply, Finsupp.sum]
          show ∑ a, Finsupp.equivFunOnFinite m a ≤ N
          rw [← hsum, ← hdegsum]
          exact hm
        · rintro ⟨c, hc, rfl⟩
          show (Finsupp.degree (Finsupp.equivFunOnFinite.symm c) : ℕ) ≤ N
          have hsum := Finsupp.equivFunOnFinite_symm_sum c
          have hdegsum : (Finsupp.degree (Finsupp.equivFunOnFinite.symm c) : ℕ) =
              (Finsupp.equivFunOnFinite.symm c).sum (fun _ n => n) := by
            simp [Finsupp.degree_apply, Finsupp.sum]
          rw [hdegsum, hsum]
          exact hc
      rw [himg]
      exact (TauCeti.finite_setOf_sum_le K N).image Finsupp.equivFunOnFinite.symm
    have hbulkFin : ∀ B : ℝ, {m : K →₀ ℕ | bulkWeight m ≤ B}.Finite := by
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine (hsumFin N).subset ?_
      intro m hm
      show (Finsupp.degree m : ℕ) ≤ N
      have h1 : ((Finsupp.degree m : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt hm hN
      exact_mod_cast le_of_lt h1
    have hρfin : ∀ B : ℝ,
        {p : ((N₁[X.over] × (Fin 3 → ℤ)) × (K →₀ ℕ)) | p.1 ∈ Wdeg ∧ ρ p ≤ B}.Finite := by
      intro B
      refine ((hEfin (B + 1)).prod (hbulkFin B)).subset ?_
      rintro ⟨q, m⟩ ⟨hqmem, hle⟩
      have hEnn : 0 ≤ E q := hEnonneg q hqmem
      have hbulk_nn : 0 ≤ bulkWeight m := by
        change (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ)
        exact Nat.cast_nonneg _
      have hle' : E q + bulkWeight m ≤ B := hle
      refine Set.mem_prod.mpr ⟨⟨hqmem, by linarith⟩, ?_⟩
      show bulkWeight m ≤ B
      linarith
    exact ⟨ρ, hρpos, hρfin⟩
  obtain ⟨ρ, hρpos, hρfin⟩ := hρexists
  let sliceDeg : K → ℤ :=
    Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
      (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  let monoW : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℤ :=
    fun l m => (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 l
      + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α))
  let sB : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → K → ℤ :=
    fun l m i => monoW l m - (2 - deg i)
  let Nbound : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ :=
    fun l m => (∑ i : K, Int.natAbs ((stride : ℤ) * sB l m i)) + 1
  have hpoint_low : ∀ (i : K) (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ),
      l ∈ Wdeg → k < -((Nbound l m : ℕ) : ℤ) → point i ((l, k) : L) m = 0 := by
    intro i l m k hl hk
    have hpt : point i ((l, k) : L) m =
        (((UW0 i).coeff ⟨l, hl⟩).coeff m).coeff k := by
      dsimp only [point]
      rw [dif_pos hl]
    rw [hpt, hUW i ⟨l, hl⟩ m k]
    by_cases hd : (stride : ℤ) ∣ k
    · rw [if_pos hd]
      let j : ℤ := k / (stride : ℤ)
      by_contra hcoeff
      have hU := hU0 i ⟨l, hl⟩ m j hcoeff
      have h2j : (2 : ℤ) * j = sB l m i := by
        dsimp only [sB, monoW, sliceDeg]
        linarith
      have h2k : (2 : ℤ) * k = (stride : ℤ) * sB l m i := by
        calc (2 : ℤ) * k = (2 : ℤ) * (j * (stride : ℤ)) := by
              rw [Int.ediv_mul_cancel hd]
          _ = ((2 : ℤ) * j) * (stride : ℤ) := by ring
          _ = sB l m i * (stride : ℤ) := by rw [h2j]
          _ = (stride : ℤ) * sB l m i := by ring
      have hsumle : Int.natAbs ((stride : ℤ) * sB l m i) ≤
          ∑ r : K, Int.natAbs ((stride : ℤ) * sB l m r) :=
        Finset.single_le_sum (f := fun r : K => Int.natAbs ((stride : ℤ) * sB l m r))
          (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
      have hNgt : Int.natAbs ((stride : ℤ) * sB l m i) < Nbound l m := by
        dsimp only [Nbound]
        omega
      have hNgtZ : (Int.natAbs ((stride : ℤ) * sB l m i) : ℤ) < (Nbound l m : ℤ) := by
        exact_mod_cast hNgt
      have hneg : -((Int.natAbs ((stride : ℤ) * sB l m i) : ℕ) : ℤ) ≤
          (stride : ℤ) * sB l m i := by
        rcases Int.natAbs_eq ((stride : ℤ) * sB l m i) with hx | hx <;> omega
      have hlt : (stride : ℤ) * sB l m i < -(Nbound l m : ℤ) := by
        have hk2 : (2 : ℤ) * k < 2 * (-(Nbound l m : ℤ)) := by linarith
        linarith
      linarith
    · rw [if_neg hd]
  have hvX_zero : ∀ (j : K) (l : L) (m : K →₀ ℕ), l.1 ∉ Wdeg → vX j l m = 0 := by
    intro j l m hl
    apply Polynomial.ext
    intro n
    rw [hvX j l m n]
    simp only [Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hentry : entry (.inl i) j i.1 l m n = 0 := by
      dsimp only [entry]
      rw [dif_neg hl]
    rw [hentry, zero_smul]
  have hvZ_zero : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ),
      l.1 ∉ Wdeg → vZ t j l m = 0 := by
    intro t j l m hl
    apply Polynomial.ext
    intro n
    rw [hvZ t j l m n]
    simp only [Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hentry : entry (.inr ⟨i.1, t, i.2⟩ : K) j i.1 l m n = 0 := by
      dsimp only [entry]
      rw [dif_neg hl]
    rw [hentry, zero_smul]
  have hvlowX : ∀ (j : K) (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low, vX j ((l, k) : L) m = 0 := by
    intro j l m
    by_cases hl : l ∈ Wdeg
    · let lo : IX → ℤ := fun i =>
        Classical.choose (hcoefW_low (.inl i) j ⟨l, hl⟩ m)
      let low0 : ℤ := -(∑ i : IX, Int.natAbs (lo i))
      refine ⟨low0, fun k hk => ?_⟩
      apply Polynomial.ext
      intro n
      rw [hvX j ((l, k) : L) m n]
      simp only [Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hle : low0 ≤ lo i := by
        have hsingle : Int.natAbs (lo i) ≤ ∑ r : IX, Int.natAbs (lo r) :=
          Finset.single_le_sum (f := fun r : IX => Int.natAbs (lo r))
            (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
        have hcast : (Int.natAbs (lo i) : ℤ) ≤
            ((∑ r : IX, Int.natAbs (lo r) : ℕ) : ℤ) := by exact_mod_cast hsingle
        have hneg : -((Int.natAbs (lo i) : ℕ) : ℤ) ≤ lo i := by
          rcases Int.natAbs_eq (lo i) with hx | hx <;> omega
        dsimp only [low0]
        linarith
      have hk' : k < lo i := lt_of_lt_of_le hk hle
      have hcoef := Classical.choose_spec (hcoefW_low (.inl i) j ⟨l, hl⟩ m) k hk' (n : ℤ)
      have hentry : entry (.inl i) j i.1 ((l, k) : L) m n = 0 := by
        dsimp only [entry]
        rw [dif_pos hl]
        rw [hcoef, mul_zero]
      rw [hentry, zero_smul]
    · refine ⟨0, fun k hk => ?_⟩
      exact hvX_zero j ((l, k) : L) m hl
  have hvlowZ : ∀ (t : Fin (r - 1)) (j : K) (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low, vZ t j ((l, k) : L) m = 0 := by
    intro t j l m
    by_cases hl : l ∈ Wdeg
    · let lo : IZ → ℤ := fun i =>
        Classical.choose (hcoefW_low (.inr ⟨i.1, t, i.2⟩ : K) j ⟨l, hl⟩ m)
      let low0 : ℤ := -(∑ i : IZ, Int.natAbs (lo i))
      refine ⟨low0, fun k hk => ?_⟩
      apply Polynomial.ext
      intro n
      rw [hvZ t j ((l, k) : L) m n]
      simp only [Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hle : low0 ≤ lo i := by
        have hsingle : Int.natAbs (lo i) ≤ ∑ r : IZ, Int.natAbs (lo r) :=
          Finset.single_le_sum (f := fun r : IZ => Int.natAbs (lo r))
            (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
        have hcast : (Int.natAbs (lo i) : ℤ) ≤
            ((∑ r : IZ, Int.natAbs (lo r) : ℕ) : ℤ) := by exact_mod_cast hsingle
        have hneg : -((Int.natAbs (lo i) : ℕ) : ℤ) ≤ lo i := by
          rcases Int.natAbs_eq (lo i) with hx | hx <;> omega
        dsimp only [low0]
        linarith
      have hk' : k < lo i := lt_of_lt_of_le hk hle
      have hcoef := Classical.choose_spec
        (hcoefW_low (.inr ⟨i.1, t, i.2⟩ : K) j ⟨l, hl⟩ m) k hk' (n : ℤ)
      have hentry : entry (.inr ⟨i.1, t, i.2⟩ : K) j i.1 ((l, k) : L) m n = 0 := by
        dsimp only [entry]
        rw [dif_pos hl]
        rw [hcoef, mul_zero]
      rw [hentry, zero_smul]
    · refine ⟨0, fun k hk => ?_⟩
      exact hvZ_zero t j ((l, k) : L) m hl
  have hτsuppX : ∀ (l : L) (m : K →₀ ℕ), l.1 ∉ Wdeg → τX l m = 0 := by
    intro l m hl
    dsimp only [τX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp : point (.inl i) l m = 0 := by
      dsimp only [point]
      rw [dif_neg hl]
    rw [hp, zero_smul]
  have hτsuppZ : ∀ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ),
      l.1 ∉ Wdeg → τZ t l m = 0 := by
    intro t l m hl
    dsimp only [τZ]
    have hsum : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K) l m • φZ i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hp : point (.inr ⟨i.1, t, i.2⟩ : K) l m = 0 := by
        dsimp only [point]
        rw [dif_neg hl]
      rw [hp, zero_smul]
    have hshift : (if l = (0, -(stride : ℤ)) ∧ m = 0 then
        (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) = 0 := by
      rw [if_neg]
      intro hcond
      have hl0 : l.1 = 0 := by
        have := congrArg (fun z : L => z.1) hcond.1
        simpa using this
      exact hl (by rw [hl0]; exact Wdeg.zero_mem)
    have hhj : (if l = 0 ∧ m = 0 then
        ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0) = 0 := by
      rw [if_neg]
      intro hcond
      have hl0 : l.1 = 0 := by
        have := congrArg (fun z : L => z.1) hcond.1
        simpa using this
      exact hl (by rw [hl0]; exact Wdeg.zero_mem)
    rw [hsum, hshift, hhj]
    simp
  let boundX : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ :=
    fun l m => if l = 0 ∧ m = 0 then 0 else Nbound l m
  have hboundX0 : boundX 0 0 = 0 := by simp [boundX]
  have hτlowX : ∀ (l : N₁[X.over] × (Fin 3 → ℤ)) (m : K →₀ ℕ) (k : ℤ),
      k < -((boundX l m : ℕ) : ℤ) → τX ((l, k) : L) m = 0 := by
    intro l m k hk
    by_cases h0 : l = 0 ∧ m = 0
    · have hk0 : k ≤ 0 := by
        have hb : boundX l m = 0 := by dsimp only [boundX]; rw [if_pos h0]
        exact le_of_lt (by simpa [hb] using hk)
      have hl0 : l = 0 := h0.1
      have hm0 : m = 0 := h0.2
      subst hl0
      subst hm0
      exact hτX_origin k hk0
    · by_cases hl : l ∈ Wdeg
      · have hkN : k < -((Nbound l m : ℕ) : ℤ) := by
          have hb : boundX l m = Nbound l m := by dsimp only [boundX]; rw [if_neg h0]
          simpa [hb] using hk
        dsimp only [τX]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hpoint_low (.inl i) l m k hl hkN, zero_smul]
      · exact hτsuppX ((l, k) : L) m hl
  have hexpFibX : ∀ x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ,
      {d : effectiveNumericalCurveClasses X.structureMap | exX d = x}.Finite := by
    intro x
    refine Set.Subsingleton.finite ?_
    intro d hd d' hd'
    have h := hd.trans hd'.symm
    dsimp only [exX] at h
    have hval : d.val = d'.val := by
      have h1 := congrArg (fun z : L => z.1.1) h
      simpa using h1
    exact Subtype.ext hval
  have hexpMemX : ∀ d : effectiveNumericalCurveClasses X.structureMap,
      (exX d).1 ∈ Wdeg := by
    intro d
    exact fourierInputMemQW_of_effective X I r hr codimension g d
  have hexpLowX : ∀ d : effectiveNumericalCurveClasses X.structureMap,
      -((boundX (exX d).1 0 : ℕ) : ℤ) ≤ (exX d).2 := by
    intro d
    have h2 : (exX d).2 = 0 := rfl
    rw [h2]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  have hfinX : ∀ (j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses X.structureMap × (L × (K →₀ ℕ)) ×
        List (L × (K →₀ ℕ)) |
        (vX j s.2.1.1 s.2.1.2 ≠ 0) ∧
        (∀ y ∈ s.2.2, τX y.1 y.2 ≠ 0) ∧
        (exX s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
    intro j l m
    exact finite_admissible_of_pole_cone (Y := X)
      (Λ := N₁[X.over] × (Fin 3 → ℤ)) (J := K)
      (exponent := exX) (cone := Wdeg) (ρ := ρ) hρpos hρfin
      (bound := boundX) hboundX0 hexpFibX hexpMemX hexpLowX
      (τ := τX) hτsuppX hτlowX (hτX_origin 0 le_rfl)
      (v := fun l m => vX j l m) (hv := fun l m hl => hvX_zero j l m hl)
      (hvlow := fun l m => hvlowX j l m) l m
  have hexZ_fst : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      (exZ d).1 = (ex.2.2 d).1 := by
    intro d
    apply Prod.ext
    · rfl
    · have h := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
      have h2 := congrArg (fun z : N₁[X.over] × (Fin 3 → ℤ) => z.2) h
      simpa using h2.symm
  have hexpFibZ : ∀ x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ,
      {d : effectiveNumericalCurveClasses cn.1.structureMap | exZ d = x}.Finite := by
    intro x
    let iZ : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
    haveI : IsClosedImmersion iZ := by dsimp only [iZ]; infer_instance
    have hiZ : iZ ≫ X.structureMap = cn.1.structureMap := by
      dsimp only [iZ]
      rw [Category.assoc]
      exact Over.w cn.2.1.hom
    by_cases hne : {d : effectiveNumericalCurveClasses cn.1.structureMap | exZ d = x}.Nonempty
    · obtain ⟨d0, hd0⟩ := hne
      refine (finitePushforwardFibers iZ hiZ (numericalInclusionPushforward iZ hiZ d0)).subset ?_
      intro d hd
      have hEq := hd.trans hd0.symm
      have hval_eq : (ex.2.2 d).1.1 = (ex.2.2 d0).1.1 := by
        have hc := congrArg (fun z : L => z.1.1) hEq
        dsimp only [exZ] at hc
        simpa using hc
      have hpush_coe : ∀ e : effectiveNumericalCurveClasses cn.1.structureMap,
          (numericalInclusionPushforward iZ hiZ e).val = (ex.2.2 e).1.1 := by
        intro e
        have h := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g e
        have h' := congrArg (fun z : N₁[X.over] × (Fin 3 → ℤ) => z.1) h
        simpa [iZ, hiZ, cn] using h'.symm
      apply Subtype.ext
      rw [hpush_coe d, hpush_coe d0]
      exact hval_eq
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty
  have hexpMemZ : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
      (exZ d).1 ∈ Wdeg := by
    intro d
    have h := fourierInputExponentZ_fst_mem X I r hr codimension g d
    rw [hexZ_fst d]
    exact h
  have hfinZ : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses cn.1.structureMap × (L × (K →₀ ℕ)) ×
        List (L × (K →₀ ℕ)) |
        (vZ t j s.2.1.1 s.2.1.2 ≠ 0) ∧
        (∀ y ∈ s.2.2, τZ t y.1 y.2 ≠ 0) ∧
        (exZ s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
    intro t j l m
    obtain ⟨boundC, hC0, hCsuper, hCpole, hCex, hCorigin⟩ :=
      geometricFourierUnitFactorization_center_bound X I r hr codimension g N
        frame.basis one frame.degree P hP t
    let boundZ : (N₁[X.over] × (Fin 3 → ℤ)) → (K →₀ ℕ) → ℕ :=
      fun l' m' => if l' = 0 ∧ m' = 0 then 0 else
        max (Nbound l' m') (if m' = 0 then stride * boundC l' 0 else 0)
    have hboundZ0 : boundZ 0 0 = 0 := by simp [boundZ]
    have hτlowZ : ∀ (l' : N₁[X.over] × (Fin 3 → ℤ)) (m' : K →₀ ℕ) (k : ℤ),
        k < -((boundZ l' m' : ℕ) : ℤ) → τZ t ((l', k) : L) m' = 0 := by
      intro l' m' k hk
      by_cases h0 : l' = 0 ∧ m' = 0
      · have hk0 : k ≤ 0 := by
          have hb : boundZ l' m' = 0 := by dsimp only [boundZ]; rw [if_pos h0]
          exact le_of_lt (by simpa [hb] using hk)
        have hl0 : l' = 0 := h0.1
        have hm0 : m' = 0 := h0.2
        subst hl0
        subst hm0
        exact hτZ_origin t k hk0
      · by_cases hl : l' ∈ Wdeg
        · have hkB : k < -((max (Nbound l' m')
              (if m' = 0 then stride * boundC l' 0 else 0) : ℕ) : ℤ) := by
            have hb : boundZ l' m' =
                max (Nbound l' m') (if m' = 0 then stride * boundC l' 0 else 0) := by
              dsimp only [boundZ]
              rw [if_neg h0]
            simpa [hb] using hk
          have hkN : k < -((Nbound l' m' : ℕ) : ℤ) := by
            have hle : ((Nbound l' m' : ℕ) : ℤ) ≤
                ((max (Nbound l' m') (if m' = 0 then stride * boundC l' 0 else 0) : ℕ) : ℤ) := by
              exact_mod_cast Nat.le_max_left _ _
            linarith
          dsimp only [τZ]
          have hsum : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K) ((l', k) : L) m' • φZ i) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hpoint_low (.inr ⟨i.1, t, i.2⟩ : K) l' m' k hl hkN, zero_smul]
          have hshift : (if ((l', k) : L) = (0, -(stride : ℤ)) ∧ m' = 0 then
              (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) = 0 := by
            rw [if_neg]
            intro hcond
            exact h0 ⟨by simpa using congrArg (fun z : L => z.1) hcond.1, hcond.2⟩
          have hhj : (if ((l', k) : L) = 0 ∧ m' = 0 then
              ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                (masterCenterBranchShift X I r hr codimension t) else 0) = 0 := by
            rw [if_neg]
            intro hcond
            exact h0 ⟨by simpa using congrArg (fun z : L => z.1) hcond.1, hcond.2⟩
          rw [hsum, hshift, hhj]
          simp
        · exact hτsuppZ t ((l', k) : L) m' hl
    have hexpLowZ : ∀ d : effectiveNumericalCurveClasses cn.1.structureMap,
        -((boundZ (exZ d).1 0 : ℕ) : ℤ) ≤ (exZ d).2 := by
      intro d
      by_cases hzero : (exZ d).1 = 0
      · have hfst0 : (ex.2.2 d).1 = 0 := by
          rw [← hexZ_fst d]
          exact hzero
        have hd0 : d = 0 :=
          (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 d hfst0
        subst hd0
        have h1 : (exZ (0 : effectiveNumericalCurveClasses cn.1.structureMap)).1 = 0 := by
          rw [hexZ_fst]
          exact congrArg Prod.fst (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
        have hb : boundZ (exZ (0 : effectiveNumericalCurveClasses cn.1.structureMap)).1 0 = 0 := by
          dsimp only [boundZ]
          rw [if_pos ⟨h1, rfl⟩]
        have hq0 : (exZ (0 : effectiveNumericalCurveClasses cn.1.structureMap)).2 = 0 := by
          dsimp only [exZ]
          rw [congrArg Prod.snd (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1]
          simp
        rw [hb, hq0]
        simp
      · have hlne : ¬ ((exZ d).1 = 0 ∧ (0 : K →₀ ℕ) = 0) := by
          intro h; exact hzero h.1
        have hbound_eq : boundZ (exZ d).1 0 =
            max (Nbound (exZ d).1 0) (stride * boundC (exZ d).1 0) := by
          dsimp only [boundZ]
          rw [if_neg hlne]
          simp
        rw [hbound_eq]
        have hmax_ge : ((stride * boundC (exZ d).1 0 : ℕ) : ℤ) ≤
            ((max (Nbound (exZ d).1 0) (stride * boundC (exZ d).1 0) : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_max_right _ _
        have hl_eq : (ex.2.2 d).1 = (exZ d).1 := (hexZ_fst d).symm
        have hC := hCex d
        rw [hl_eq] at hC
        have hmul : -(((stride * boundC (exZ d).1 0 : ℕ) : ℤ)) ≤
            (stride : ℤ) * (ex.2.2 d).2 := by
          have hm := Int.mul_le_mul_of_nonneg_left hC (le_of_lt hstride_pos)
          have h1 : (stride : ℤ) * (-((boundC (exZ d).1 0 : ℕ) : ℤ)) =
              -(((stride * boundC (exZ d).1 0 : ℕ) : ℤ)) := by
            push_cast
            ring
          rw [h1] at hm
          exact hm
        have hqeq : (exZ d).2 = (stride : ℤ) * (ex.2.2 d).2 := rfl
        rw [hqeq]
        linarith
    exact finite_admissible_of_pole_cone (Y := cn.1)
      (Λ := N₁[X.over] × (Fin 3 → ℤ)) (J := K)
      (exponent := exZ) (cone := Wdeg) (ρ := ρ) hρpos hρfin
      (bound := boundZ) hboundZ0 hexpFibZ hexpMemZ hexpLowZ
      (τ := τZ t) (hτsupp := fun l m hl => hτsuppZ t l m hl) hτlowZ
      (hτZ_origin t 0 le_rfl)
      (v := fun l m => vZ t j l m) (hv := fun l m hl => hvZ_zero t j l m hl)
      (hvlow := fun l m => hvlowZ t j l m) l m
  have hexpFibY : ∀ x : L,
      {d : effectiveNumericalCurveClasses Xt.structureMap | exY d = x}.Finite := by
    intro x
    refine Set.Subsingleton.finite ?_
    intro d hd d' hd'
    have hY := hd.trans hd'.symm
    have hpush_eq : (ex.2.1 d).1 = (ex.2.1 d').1 := by
      have h := congrArg (fun z : L => z.1.1) hY
      dsimp only [exY] at h
      simpa using h
    have hq_eq : (ex.2.1 d).2 2 = (ex.2.1 d').2 2 := by
      have h := congrArg (fun z : L => z.2) hY
      dsimp only [exY] at h
      have hc : ((stride : ℤ) * ((r : ℤ) - 1)) ≠ 0 := by
        have hs : (1 : ℤ) ≤ (stride : ℤ) := by exact_mod_cast hstride_pos_nat
        have hr1 : (1 : ℤ) ≤ (r : ℤ) - 1 := by
          have := hr; omega
        exact mul_ne_zero (by linarith) (by linarith)
      exact mul_left_cancel₀ hc h
    haveI : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    haveI : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
      inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
    let push := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.over.hom = (Over.mk (I.blowUpπ ≫ X.over.hom)).hom)
    let exc := degreeOnNumericalQuotient (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
      g.ordinaryCartier.toInvertibleSheaf.dual
    have hbd1 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g d
    have hbd2 := masterFourierNovikovExponents_blowup_apply X I r hr codimension g d'
    have hpush_eq' : ((masterFourierNovikovExponents X I r hr codimension g).2.1 d).1 =
        ((masterFourierNovikovExponents X I r hr codimension g).2.1 d').1 := hpush_eq
    rw [hbd1, hbd2] at hpush_eq'
    have hq_eq' : ((masterFourierNovikovExponents X I r hr codimension g).2.1 d).2 2 =
        ((masterFourierNovikovExponents X I r hr codimension g).2.1 d').2 2 := hq_eq
    rw [hbd1, hbd2] at hq_eq'
    have hpush_val : push d.val = push d'.val := by simpa using hpush_eq'
    have hexc_val : exc d.val = exc d'.val := by
      simpa [exc] using hq_eq'
    have hinj := blowupPushforwardExceptionalDegree_injective X I r hr codimension g
    exact Subtype.ext (hinj (Prod.ext hpush_val hexc_val))
  have hfinY : ∀ (j : K) (l : L) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
        List (L × (K →₀ ℕ)) |
        (unitColumn j s.2.1.1 s.2.1.2 ≠ 0) ∧
        (∀ y ∈ s.2.2, τY y.1 y.2 ≠ 0) ∧
        (exY s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite := by
    classical
    intro j l m
    let Yentries : Finset (L × (K →₀ ℕ)) :=
      Finset.univ.image (fun a : K => (((0 : L), Finsupp.single a 1)))
    have hYentries_mem : ∀ a : K,
        (((0 : L), Finsupp.single a 1) : L × (K →₀ ℕ)) ∈ Yentries := by
      intro a
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    let Tset : Set (effectiveNumericalCurveClasses Xt.structureMap × List (L × (K →₀ ℕ))) :=
      {p | exY p = l} ×ˢ
        {list : List (L × (K →₀ ℕ)) |
          list.length = Finsupp.degree m ∧ ∀ y ∈ list, y ∈ Yentries}
    have hlistFin : ∀ r : ℕ,
        {list : List (L × (K →₀ ℕ)) |
          list.length = r ∧ ∀ y ∈ list, y ∈ Yentries}.Finite := by
      intro r
      induction r with
      | zero =>
        refine (Set.finite_singleton ([] : List (L × (K →₀ ℕ)))).subset ?_
        intro l hl
        obtain ⟨hlen, -⟩ := hl
        cases l with
        | nil => simp
        | cons _ _ => simp at hlen
      | succ r ih =>
        refine (((Yentries.finite_toSet).prod ih).image
          (fun p : (L × (K →₀ ℕ)) × List (L × (K →₀ ℕ)) => p.1 :: p.2)).subset ?_
        intro l hl
        obtain ⟨hlen, hmem⟩ := hl
        cases l with
        | nil => simp at hlen
        | cons y ys =>
          refine ⟨(y, ys), ?_, rfl⟩
          refine Set.mem_prod.mpr ⟨hmem y (by simp), ?_⟩
          exact ⟨by simpa using hlen, fun z hz => hmem z (by simp [hz])⟩
    have hTfin : Tset.Finite := by
      dsimp only [Tset]
      exact (hexpFibY l).prod (hlistFin (Finsupp.degree m))
    let f : effectiveNumericalCurveClasses Xt.structureMap × List (L × (K →₀ ℕ)) →
        effectiveNumericalCurveClasses Xt.structureMap × (L × (K →₀ ℕ)) ×
          List (L × (K →₀ ℕ)) :=
      fun p => (p.1, ((0 : L), (0 : K →₀ ℕ)), p.2)
    refine (hTfin.image f).subset ?_
    intro s hs
    obtain ⟨hsunit, hsτ, hsum⟩ := hs
    have hs1 : s.2.1 = ((0 : L), (0 : K →₀ ℕ)) := by
      have hcond : s.2.1.1 = 0 ∧ s.2.1.2 = 0 := by
        by_contra hc
        have hzero : unitColumn j s.2.1.1 s.2.1.2 = 0 := by
          dsimp only [unitColumn]
          rw [if_neg hc]
        exact hsunit hzero
      exact Prod.ext hcond.1 hcond.2
    have hylist : ∀ y ∈ s.2.2, y.1 = 0 ∧ ∃ a : K, y.2 = Finsupp.single a 1 := by
      intro y hy
      have hyτ : τY y.1 y.2 ≠ 0 := hsτ y hy
      have hyL : y.1 = 0 := by
        by_contra hne
        apply hyτ
        dsimp only [τY]
        rw [if_neg hne]
      refine ⟨hyL, ?_⟩
      by_contra hno
      apply hyτ
      dsimp only [τY]
      rw [if_pos hyL]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg]
      intro h; exact hno ⟨a, h⟩
    have hlist_entries : ∀ y ∈ s.2.2, y ∈ Yentries := by
      intro y hy
      obtain ⟨hyL, a, hya⟩ := hylist y hy
      have hyform : y = ((0 : L), Finsupp.single a 1) := Prod.ext hyL hya
      rw [hyform]
      exact hYentries_mem a
    have hlistL_of : ∀ (Lst : List (L × (K →₀ ℕ))),
        (∀ y ∈ Lst, y.1 = 0) → (Lst.sum).1 = 0 := by
      intro Lst
      induction Lst with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        have hy := h y (by simp)
        have hys : ∀ z ∈ ys, z.1 = 0 := fun z hz => h z (by simp [hz])
        simp [List.sum_cons, hy, ih hys]
    have hlistL : (s.2.2.sum).1 = 0 :=
      hlistL_of s.2.2 (fun y hy => (hylist y hy).1)
    have hsumL : exY s.1 = l := by
      have h := congrArg (fun z : L × (K →₀ ℕ) => z.1) hsum
      have hB : s.2.1.1 = 0 := by rw [hs1]
      simpa [hB, hlistL] using h
    have hsumBulk : (s.2.2.sum).2 = m := by
      have h := congrArg (fun z : L × (K →₀ ℕ) => z.2) hsum
      have hB : s.2.1.2 = 0 := by rw [hs1]
      simpa [hB] using h
    have hylist_eqform : ∀ y ∈ s.2.2, ∃ a : K, y = ((0 : L), Finsupp.single a 1) := by
      intro y hy
      obtain ⟨hyL, a, hya⟩ := hylist y hy
      exact ⟨a, Prod.ext hyL hya⟩
    have hlist_eq : ∀ (Lst : List (L × (K →₀ ℕ))),
        (∀ y ∈ Lst, ∃ a : K, y = ((0 : L), Finsupp.single a 1)) →
        (Lst.sum).2.degree = Lst.length := by
      intro Lst
      induction Lst with
      | nil => intro _; simp
      | cons y ys ih =>
        intro h
        obtain ⟨a, hya⟩ := h y (by simp)
        have hys : ∀ z ∈ ys, ∃ a, z = ((0 : L), Finsupp.single a 1) :=
          fun z hz => h z (by simp [hz])
        have hydeg : y.2.degree = 1 := by
          rw [hya]
          simp [Finsupp.degree_single]
        rw [List.sum_cons]
        have hsum2 : (y + ys.sum).2 = y.2 + (ys.sum).2 := rfl
        rw [hsum2, map_add, hydeg, ih hys]
        simp [Nat.add_comm]
    have hlen : s.2.2.length = Finsupp.degree m := by
      have hdeg := hlist_eq s.2.2 hylist_eqform
      rw [← hdeg, hsumBulk]
    refine ⟨(s.1, s.2.2), ?_, ?_⟩
    · exact Set.mem_prod.mpr ⟨hsumL, ⟨hlen, hlist_entries⟩⟩
    · exact Prod.ext rfl (Prod.ext hs1.symm rfl)
  exact ⟨hfinY, hfinX, hfinZ⟩

end HodgeAtoms
