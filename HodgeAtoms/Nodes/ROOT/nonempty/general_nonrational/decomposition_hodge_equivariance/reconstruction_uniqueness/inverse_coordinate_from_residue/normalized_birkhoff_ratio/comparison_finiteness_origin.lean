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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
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

/-- The quantum connections in coefficients. Over the full curve monoid of the master blowup, the
matrix `ΨW` of the reconstruction input carries the connection of the blowup, at the point whose
coordinates are the bulk variables, to the connections of the base and of the center branches at the
points with coordinates `UW`, in every bulk direction and in every divisor direction coming from a
class `ξ` of the base and from the two auxiliary curve coordinates. -/
theorem comparison_finiteness_origin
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
    ∀ V0 U0 UW0 : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V0 →
    (∀ i, NovikovSuperSubstitution p eW V0 (target i) (U0 i)) →
    (∀ i d m k, (((UW0 i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U0 i).coeff d).coeff m).coeff (k / stride) else 0) →
    -- the points, with the constant divisor of a branch moved into the character
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then (((UW0 i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 else 0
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
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ));
        (
    ∀ (i : K) (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
          (((U0 i).coeff d).coeff n).coeff k ≠ 0 →
          ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
             - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
               (fun i : Σ q, ιX q => (i.1 : ℤ))
               (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
             = 2 - deg i)
        ) ∧
        (
    ∀ k : ℤ, k ≤ 0 →
          τX (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0
        ) ∧
        (
    ∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 →
          τZ t (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0
        ) ∧
        (
    ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (τY l m) n ≠ 0 →
          (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j))
        ) ∧
        (
    ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (τX l m) n ≠ 0 →
          (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j))
        ) ∧
        (
    ∀ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) (n : ℕ), (τZ t l m) n ≠ 0 →
          (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j))
        ) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ
  -- the admissible inverse is the homogeneous one: uniqueness pins it down
  have hblowup := finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  obtain ⟨-, V, hVdpair, hVuniq, hVconst, hVexists, hVhom, hVsubst⟩ := hblowup
  have hV0eq : V0 = V :=
    hVuniq V0 (fun α => ((isAdmissibleCoordinateInverse_iff p eW maps.1 V0).mp adm α).2.2)
  have hmap := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  obtain ⟨hmap1, hmap2, hmap3⟩ := hmap
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hsumCast2 : ∀ (n : K →₀ ℕ) (g : K → ℕ → ℤ), ((n.sum g : ℤ) : ZMod 2)
      = n.sum fun α e => ((g α e : ℤ) : ZMod 2) := by
    intro n g
    rw [Finsupp.sum, Finsupp.sum]
    push_cast
    rfl
  have hslice : ∀ α : K, ((Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
      (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α : ℤ) : ZMod 2)
      = p α := by
    intro α
    cases α with
    | inl i => norm_cast
    | inr i =>
      show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      simp [h2]
  have hmono2 : ∀ (i : K) (n : K →₀ ℕ) (d : ↥Wdeg) (k : ℤ),
      ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
         - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
           (fun i : Σ q, ιX q => (i.1 : ℤ))
           (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
         = 2 - deg i) →
      (n.sum fun α e => (e : ZMod 2) * p α) = p i := by
    intro i n d k hcon
    have hge : Even ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val) :=
      equivariantCurveLattice_degree_even (R := ℂ) (X := X.over) I r hr codimension _ g d.val
    have e2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    have hsum2 : ((n.sum fun α e => (e : ℤ) * (2 - Sum.elim
          (fun i : Σ q, ιX q => (i.1 : ℤ))
          (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α)
        : ℤ) : ZMod 2)
        = n.sum fun α e => (e : ZMod 2) * p α := by
      rw [hsumCast2]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, e2, zero_sub, hneg, hslice]
    have hgr2 : (((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
        d.val : ℤ) : ZMod 2) = 0 := by
      obtain ⟨m', hm'⟩ := hge
      have hm'' : ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
          d.val : ℤ) = 2 * (m' : ℤ) := by
        have h1 : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
            d.val = m' + m' := hm'
        rw [h1]
        push_cast
        ring
      rw [hm'', Int.cast_mul, e2, zero_mul]
    have hcastI : ∀ i : K, ((2 - deg i : ℤ) : ZMod 2) = p i := by
      intro i
      cases i with
      | inl a =>
        show ((2 - ((a.1 : ℕ) : ℤ) : ℤ) : ZMod 2) = (a.1 : ZMod 2)
        rw [Int.cast_sub, Int.cast_ofNat, h2, zero_sub, hneg, Int.cast_natCast]
      | inr b =>
        show ((2 - ((b.1 : ℕ) : ℤ) : ℤ) : ZMod 2) = (b.1 : ZMod 2)
        rw [Int.cast_sub, Int.cast_ofNat, h2, zero_sub, hneg, Int.cast_natCast]
    have hcon2 := congrArg (fun z : ℤ => (z : ZMod 2)) hcon
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, e2, zero_mul, hgr2, hsum2, hcastI] at hcon2
    simpa using hcon2
  -- the substituted series is homogeneous: its nonzero coefficients land in one degree
  have hnsub' : ∀ i : K, NovikovSuperSubstitution p eW V (target i) (U0 i) := by
    intro i
    have h1 := nsub i
    rw [hV0eq] at h1
    exact h1
  have hU0 : ∀ (i : K) (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
      (((U0 i).coeff d).coeff n).coeff k ≠ 0 →
      ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
         - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
           (fun i : Σ q, ιX q => (i.1 : ℤ))
           (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
         = 2 - deg i) := by
    intro i d n k hu
    have hfd : ∀ (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
        ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
           - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
             (fun i : Σ q, ιX q => (i.1 : ℤ))
             (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
           ≠ 2 - deg i) →
        (((target i).coeff d).coeff n).coeff k = 0 := by
      cases i with
      | inl a => exact hmap2 a
      | inr b => exact hmap3 b.2.1 ⟨b.1, b.2.2⟩
    have hvan := hVsubst (2 - deg i) (target i) (U0 i) hfd (hnsub' i) d n k
    by_contra hcon
    exact hu (hvan hcon)
  -- a nonzero point has the parity of its class
  have hpoint : ∀ (i : K) (l : L) (m : K →₀ ℕ), point i l m ≠ 0 →
      ((m.sum fun j k => (k : ℤ) * deg j : ℤ) : ZMod 2) = p i := by
    intro i l m hp0
    by_cases hl : l.1 ∈ Wdeg
    · have hne : (((UW0 i).coeff ⟨l.1, hl⟩).coeff m).coeff l.2 ≠ 0 := by
        have hp0' : (if hl' : l.1 ∈ Wdeg then
            (((UW0 i).coeff ⟨l.1, hl'⟩).coeff m).coeff l.2 else 0) ≠ 0 := hp0
        rw [dif_pos hl] at hp0'
        exact hp0'
      have hkw : (stride : ℤ) ∣ l.2 ∧
          (((U0 i).coeff ⟨l.1, hl⟩).coeff m).coeff (l.2 / (stride : ℤ)) ≠ 0 := by
        rw [hUW i ⟨l.1, hl⟩ m l.2] at hne
        by_cases hdiv : (stride : ℤ) ∣ l.2
        · rw [if_pos hdiv] at hne
          exact ⟨hdiv, hne⟩
        · rw [if_neg hdiv] at hne
          exact absurd rfl hne
      obtain ⟨-, hk'⟩ := hkw
      have hmon := hU0 i ⟨l.1, hl⟩ m (l.2 / (stride : ℤ)) hk'
      have hsum := hmono2 i m ⟨l.1, hl⟩ (l.2 / (stride : ℤ)) hmon
      have hdegcast : ((m.sum fun j k => (k : ℤ) * deg j : ℤ) : ZMod 2)
          = m.sum fun j k => (k : ZMod 2) * p j := by
        rw [hsumCast2]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases j with
        | inl a =>
          show (((m (Sum.inl a) : ℤ) * ((a.1 : ℕ) : ℤ) : ℤ) : ZMod 2)
            = ((m (Sum.inl a) : ℕ) : ZMod 2) * (a.1 : ZMod 2)
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        | inr b =>
          show (((m (Sum.inr b) : ℤ) * ((b.1 : ℕ) : ℤ) : ℤ) : ZMod 2)
            = ((m (Sum.inr b) : ℕ) : ZMod 2) * (b.1 : ZMod 2)
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      rw [hdegcast, hsum]
    · exfalso
      apply hp0
      show (if hl' : l.1 ∈ Wdeg then _ else 0) = 0
      rw [dif_neg hl]
  -- parity of the families, needed for the change of basis
  have hparityY : ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (τY l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro l m n hne
    have hτY : ∀ l m, τY l m = if l = 0 then (∑ a, if m = Finsupp.single a 1 then bXt a else 0) else 0 :=
      fun _ _ => rfl
    by_cases hl : l = 0
    · subst hl
      rw [hτY, if_pos rfl] at hne
      rw [DirectSum.sum_apply] at hne
      by_cases hm : ∃ a : K, m = Finsupp.single a 1
      · obtain ⟨a, rfl⟩ := hm
        have hinj : Function.Injective (fun a : K => Finsupp.single a (1 : ℕ)) :=
          Finsupp.single_left_injective one_ne_zero
        have h0 : ∀ b ∈ Finset.univ, b ≠ a →
            (if Finsupp.single a 1 = Finsupp.single b 1 then bXt b else 0) n = 0 := by
          intro b _ hb
          rw [if_neg (fun hcon => hb (hinj hcon).symm)]
          exact DirectSum.zero_apply _
        rw [Finset.sum_eq_single a h0 (fun hmem => absurd (Finset.mem_univ a) hmem),
          if_pos rfl] at hne
        rw [hXt a] at hne
        have hn : n = Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2) a := by
          by_contra hc
          exact hne (finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ a n hc)
        have hsum : (Finsupp.single a 1).sum (fun j (k : ℕ) => (k : ℤ) * deg j) = deg a := by
          have h00 : (fun j (k : ℕ) => (k : ℤ) * deg j) a 0 = 0 := by simp
          rw [Finsupp.sum_single_index h00]
          simp
        rw [hsum]
        rcases a with ⟨q, i⟩ | ⟨q, t, i⟩
        · have hdeg : deg (Sum.inl ⟨q, i⟩ : K) = (q : ℤ) := rfl
          have hn' : n = q := hn
          rw [hdeg, hn']
          exact (Int.odd_natCast q).symm
        · have hdeg : deg (Sum.inr ⟨q, (t, i)⟩ : K) = (q : ℤ) := rfl
          have hn' : n = 2 * t.val + q + 2 := hn
          rw [hdeg, hn', Int.odd_natCast]
          simp only [Nat.odd_iff]
          omega
      · exfalso
        push_neg at hm
        have hzero : ∀ a : K, (if m = Finsupp.single a 1 then bXt a else 0) n = 0 := by
          intro a
          rw [if_neg (hm a)]
          exact DirectSum.zero_apply _
        rw [Finset.sum_eq_zero (fun a _ => hzero a)] at hne
        exact hne rfl
    · have hz : (τY l m) n = 0 := by
        rw [hτY, if_neg hl]
        exact DirectSum.zero_apply _
      exact absurd hz hne
  have hparityX : ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (τX l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro l m n hne
    have hτX : ∀ l m, τX l m = ∑ i, point (Sum.inl i) l m • φX i := fun _ _ => rfl
    rw [hτX] at hne
    rw [DirectSum.sum_apply] at hne
    have hterm : ∀ i : IX, (point (Sum.inl i) l m • φX i) n =
        point (Sum.inl i) l m • if h : i.1 = n then Eq.recOn h (bX i.1 i.2) else 0 := by
      intro i
      show point (Sum.inl i) l m • (φX i) n = _
      congr 1
      show (φX i) n = _
      rw [show (φX i) = DirectSum.of (fun q => (TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) i.1 ((bX i.1 i.2)) from rfl, DirectSum.of_apply]
    have hex : ∃ i : IX, i.1 = n ∧ point (Sum.inl i) l m ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hz : ∀ i : IX, (point (Sum.inl i) l m • φX i) n = 0 := by
        intro i
        by_cases h01 : i.1 = n
        · rw [hterm i, dif_pos h01, hcon i h01, zero_smul]
        · rw [hterm i, dif_neg h01, smul_zero]
      rw [Finset.sum_eq_zero (fun i _ => hz i)] at hne
      exact hne rfl
    obtain ⟨i, hn, hp⟩ := hex
    have hpointX := hpoint (Sum.inl i) l m hp
    have h1 : Odd n ↔ (n : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.symm
    have h2 : Odd (m.sum fun j k => (k : ℤ) * deg j) ↔
        ((m.sum fun j k => (k : ℤ) * deg j : ℤ) : ZMod 2) = 1 :=
      ZMod.intCast_eq_one_iff_odd.symm
    have hpn : p (Sum.inl i) = (n : ZMod 2) := by
      rw [← hn]
      rfl
    rw [h1, h2, hpointX, hpn]
  have hparityZ : ∀ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) (n : ℕ), (τZ t l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro t l m n hne
    have hτZ : ∀ t l m, τZ t l m =
        (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K) l m • φZ i) +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1
          else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0) := fun _ _ _ => rfl
    have hφZ : ∀ i : IZ, i.1 ≠ n → (φZ i) n = 0 := by
      intro i hi01
      show (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2))) n = 0
      rw [ordinaryCohomologyPullback_of]
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi01)
    have h1 : Odd n ↔ (n : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.symm
    have h2 : Odd (m.sum fun j k => (k : ℤ) * deg j) ↔
        ((m.sum fun j k => (k : ℤ) * deg j : ℤ) : ZMod 2) = 1 :=
      ZMod.intCast_eq_one_iff_odd.symm
    by_cases hm : m = 0
    · subst hm
      have hsum0 : ((0 : K →₀ ℕ).sum fun j k => (k : ℤ) * deg j) = 0 := by
        simp [Finsupp.sum]
      rw [hsum0]
      have h0 : ¬ Odd (0 : ℤ) := by
        rw [Int.odd_iff]
        decide
      refine iff_of_false ?_ h0
      intro hodd
      obtain ⟨k, hk⟩ := hodd
      apply hne
      clear hne
      have hn0 : n ≠ 0 := by omega
      have hn2 : n ≠ 2 := by omega
      rw [hτZ, DirectSum.sub_apply, DirectSum.add_apply]
      have hAn : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K) l (0 : K →₀ ℕ) • φZ i) n = 0 := by
        rw [DirectSum.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h01 : i.1 = n
        · have hpp : point (.inr ⟨i.1, t, i.2⟩ : K) l (0 : K →₀ ℕ) = 0 := by
            by_contra hp0
            have hpt := hpoint (.inr ⟨i.1, t, i.2⟩ : K) l 0 hp0
            rw [show ((0 : K →₀ ℕ).sum fun j k => (k : ℤ) * deg j) = 0 from
              by simp [Finsupp.sum], Int.cast_zero] at hpt
            have hpt2 : p (.inr ⟨i.1, t, i.2⟩ : K) = (i.1 : ZMod 2) := rfl
            rw [hpt2, h01] at hpt
            have hZ1 : (n : ZMod 2) = 1 := Odd.natCast_zmod_two ⟨k, hk⟩
            rw [hZ1] at hpt
            exact zero_ne_one hpt
          show point (.inr ⟨i.1, t, i.2⟩ : K) l (0 : K →₀ ℕ) • (φZ i) n = 0
          rw [hpp, zero_smul]
        · show point (.inr ⟨i.1, t, i.2⟩ : K) l (0 : K →₀ ℕ) • (φZ i) n = 0
          rw [hφZ i h01, smul_zero]
      have hBn : (if l = (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0 then
            (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) n = 0 := by
        by_cases hcond : l = (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0
        · rw [if_pos hcond]
          show (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • ((1 : HZ) n) = 0
          rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hn0, smul_zero]
        · rw [if_neg hcond]
          exact DirectSum.zero_apply _
      have hCn : (if l = 0 ∧ (0 : K →₀ ℕ) = 0 then
            ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t) else 0) n = 0 := by
        by_cases hcond : l = 0 ∧ (0 : K →₀ ℕ) = 0
        · rw [if_pos hcond, masterCenterBranchShift_def]
          show (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of _ 2 _)) n = 0
          rw [ordinaryCohomologyPullback_of]
          exact DirectSum.of_eq_of_ne _ _ _ hn2
        · rw [if_neg hcond]
          exact DirectSum.zero_apply _
      rw [hAn, hBn, hCn, add_zero, sub_zero]
    · have hBm : (if l = (0, -(stride : ℤ)) ∧ m = 0 then
            (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) else 0) n = 0 := by
        rw [if_neg (fun h => hm h.2)]
        exact DirectSum.zero_apply _
      have hCm : (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ
            (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension t) else 0) n = 0 := by
        rw [if_neg (fun h => hm h.2)]
        exact DirectSum.zero_apply _
      rw [hτZ, DirectSum.sub_apply, DirectSum.add_apply, hBm, hCm, sub_zero, add_zero] at hne
      rw [DirectSum.sum_apply] at hne
      have hex : ∃ i : IZ, i.1 = n ∧ point (.inr ⟨i.1, t, i.2⟩ : K) l m ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have hz : ∀ i : IZ, (point (.inr ⟨i.1, t, i.2⟩ : K) l m • φZ i) n = 0 := by
          intro i
          by_cases h01 : i.1 = n
          · show point (.inr ⟨i.1, t, i.2⟩ : K) l m • (φZ i) n = 0
            rw [hcon i h01, zero_smul]
          · show point (.inr ⟨i.1, t, i.2⟩ : K) l m • (φZ i) n = 0
            rw [hφZ i h01, smul_zero]
        rw [Finset.sum_eq_zero (fun i _ => hz i)] at hne
        exact hne rfl
      obtain ⟨i, hn, hp⟩ := hex
      have hpt := hpoint (.inr ⟨i.1, t, i.2⟩ : K) l m hp
      have hp2 : p (.inr ⟨i.1, t, i.2⟩ : K) = (i.1 : ZMod 2) := rfl
      rw [hp2, hn] at hpt
      rw [h1, h2, hpt]
  -- finiteness of the admissible convolution systems (the step-3 hypothesis)
  classical
  have hcoefW_low : ∀ (a b : K) (d : ↥Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low, ∀ z : ℤ, coefW (ΨW a b) d m k z = 0 := by
    intro a b d m
    let Ls : LaurentSeries (LaurentPolynomial ℂ) := ((ΨW a b).coeff d).coeff m
    obtain ⟨lo, hlo⟩ := laurentSeries_coeff_low Ls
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
  obtain ⟨ρ, hρpos, hρfin⟩ := exists_master_pole_weight (K := K) X I r hr codimension g ampleW
  have hV0origin : ∀ a : K, ((V0 a).coeff 0).coeff 0 = 0 := by
    intro a
    rw [hV0eq]
    exact hVconst a
  have hU0origin : ∀ i : K, ((U0 i).coeff 0).coeff 0 = ((target i).coeff 0).coeff 0 := by
    intro i
    refine novikovSuperSubstitution_origin (par := p) (energy := eW) ?_ ?_ (hnsub' i)
    · intro β hβ
      exact he_pos.1 β hβ
    · intro a
      exact hVconst a
  let hjZ (t : Fin (r - 1)) : HZ :=
    ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (masterCenterBranchShift X I r hr codimension t)
  let shiftZ (t : Fin (r - 1)) : HZ :=
    (((r : ℂ) - 1) * lambdaPhase r t.val) • (1 : HZ)
  let etaZ (t : Fin (r - 1)) (j : ℤ) : HZ :=
    (if j = 0 then hjZ t else 0) + (P.center t).primary (0, j) 0 -
      (if j = -1 then shiftZ t else 0)
  have hmap_origin := finiteSliceNormalizedSeries_target_origin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt
  obtain ⟨hmap_origin_base, hmap_origin_center⟩ := hmap_origin
  have htarget_base_origin : ∀ (i : Σ q, ιX q) (j : ℤ),
      (((target (.inl i)).coeff 0).coeff 0).coeff j =
        if ((r - 1 : ℕ) : ℤ) ∣ j then
          (bX i.1).repr (P.source.primary ((-(j / ((r - 1 : ℕ) : ℤ))) •
            qExponent (N₁[X.over])) 0 i.1) i.2
        else 0 := by
    intro i j
    simpa [target] using hmap_origin_base i j
  have htarget_center_origin : ∀ (t : Fin (r - 1)) (i : Σ q, ιZ q) (j : ℤ),
      (((target (.inr ⟨i.1, t, i.2⟩ : K)).coeff 0).coeff 0).coeff j =
        (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (etaZ t j) i.1) i.2 := by
    intro t i j
    have h := hmap_origin_center t i j
    dsimp only [target, etaZ, hjZ, shiftZ, maps, uX, uZ] at h ⊢
    exact h
  have hpull_hom : ∀ x : HZ,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) x = x := by
    intro x
    exact masterCenterNormalData_pullback_apply X I r hr codimension x
  have hpull_inv : ∀ x : HZ,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x := by
    intro x
    exact comparison_center_inv_pullback X I r hr codimension x
  have hbasis_sum_Z : ∀ v : HZ,
      (∑ i : IZ, (bZ i.1).repr (v i.1) i.2 • φZ i) = v := by
    intro v
    have hBZrepr : ∀ i : IZ,
        (DFinsupp.basis bZ).repr v i = (bZ i.1).repr (v i.1) i.2 := by
      intro i
      exact DFinsupp.basis_repr bZ v i
    have hBZapply : ∀ i : IZ, (DFinsupp.basis bZ) i = φZ i := by
      intro i
      have h1 : (DFinsupp.basis bZ) i =
          DirectSum.of (fun q : ℕ => (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q : Type))
            i.1 (bZ i.1 i.2) := by
        rw [DFinsupp.basis_apply (R := ℂ) bZ i]
        rfl
      refine h1.trans ?_
      dsimp only [φZ]
      exact (hpull_hom _).symm
    have hstep : (∑ i : IZ, (bZ i.1).repr (v i.1) i.2 • φZ i)
        = ∑ i : IZ, (DFinsupp.basis bZ).repr v i • (DFinsupp.basis bZ) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBZrepr i, hBZapply i]
      rfl
    exact hstep.trans (Module.Basis.sum_repr (DFinsupp.basis bZ) v)
  have hQ2 : ∀ q ∈ Wdeg, q.2 2 = 0 := by
    intro q hq
    exact masterQW_snd_two_eq_zero X I r hr codimension g ampleW N q hq
  have hQ0 : ∀ q ∈ Wdeg, 0 ≤ q.2 0 := by
    intro q hq
    exact qwCoordZero_nonneg X.over I r hr codimension g q hq
  have hd0pos : (0 : ℤ) < ((r - 1 : ℕ) : ℤ) := by
    have h1 : 0 < r - 1 := Nat.sub_pos_of_lt (by omega)
    exact_mod_cast h1
  have hqExp_not_mem : ∀ m : ℕ, 1 ≤ m →
      (m : ℤ) • qExponent (N₁[X.over]) ∉
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
    intro m hm
    rw [fourierInputCX_eq X I r hr codimension g]
    refine sourceCone_not_mem hQ2 hQ0 ?_ ?_
    · change (m : ℤ) * (qExponent (N₁[X.over])).2 0 = 0
      have hq0 : (qExponent (N₁[X.over])).2 0 = 0 := rfl
      rw [hq0, mul_zero]
    · have hcoord2 : ((m : ℤ) • qExponent (N₁[X.over])).2 2 = -(m : ℤ) := by
        change (m : ℤ) * (qExponent (N₁[X.over])).2 2 = -(m : ℤ)
        have hq2 : (qExponent (N₁[X.over])).2 2 = -1 := rfl
        rw [hq2]
        ring
      rw [hcoord2]
      have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      linarith
  have hsource_primary_q_zero : ∀ m : ℕ, 1 ≤ m →
      P.source.primary ((m : ℤ) • qExponent (N₁[X.over])) 0 = 0 := by
    intro m hm
    exact (P.source.support ((m : ℤ) • qExponent (N₁[X.over])) 0
      (Or.inl (hqExp_not_mem m hm))).1
  have hsource_primary_0 : P.source.primary 0 0 = 0 := by
    have hsrc := masterFourierSource_primary_class_zero X I r hr codimension g h bX bZ
      uX uZ frame one hOne P hP
    refine hsrc.2 0 ?_
    intro c hc
    have hval : (0 : ℕ) = 1 := by
      simpa using congrArg (fun f : (Fin N ×ₗ ℕ) →₀ ℕ => f c) hc
    omega
  have hpointX_origin_zero : ∀ (i : IX) (k : ℤ), k ≤ 0 →
      point (.inl i) (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0 := by
    intro i k hk
    have hmem : (0 : N₁[X.over] × (Fin 3 → ℤ)) ∈ Wdeg := Wdeg.zero_mem
    have hpt : point (.inl i) (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 =
        (((UW0 (.inl i)).coeff (0 : ↥Wdeg)).coeff 0).coeff k := by
      dsimp only [point]
      rw [dif_pos hmem]
      rfl
    rw [hpt, hUW (.inl i) (0 : ↥Wdeg) 0 k]
    by_cases hd : (stride : ℤ) ∣ k
    · rw [if_pos hd]
      let j : ℤ := k / (stride : ℤ)
      have hUeq : (((U0 (.inl i)).coeff (0 : ↥Wdeg)).coeff 0).coeff j =
          (((target (.inl i)).coeff 0).coeff 0).coeff j := by
        have h := congrArg (fun a : LaurentSeries ℂ => a.coeff j) (hU0origin (.inl i))
        exact h
      rw [hUeq, htarget_base_origin i j]
      by_cases hrdiv : ((r - 1 : ℕ) : ℤ) ∣ j
      · rw [if_pos hrdiv]
        let m : ℕ := (-(j / ((r - 1 : ℕ) : ℤ))).toNat
        have hjle : j ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg hk hstride_pos
        have hnonneg : 0 ≤ -(j / ((r - 1 : ℕ) : ℤ)) := by
          have hq := Int.ediv_nonpos_of_nonpos_of_neg hjle hd0pos
          linarith
        have hmcast : (m : ℤ) = -(j / ((r - 1 : ℕ) : ℤ)) := Int.toNat_of_nonneg hnonneg
        have hsmul : ((-(j / ((r - 1 : ℕ) : ℤ))) • qExponent (N₁[X.over])) =
            (m : ℤ) • qExponent (N₁[X.over]) := by rw [hmcast]
        rw [hsmul]
        by_cases hm0 : m = 0
        · rw [hm0]
          have hz : ((0 : ℕ) : ℤ) • qExponent (N₁[X.over]) = 0 := by
            rw [Nat.cast_zero, zero_zsmul]
          rw [hz, hsource_primary_0]
          simp
        · rw [hsource_primary_q_zero m (Nat.pos_of_ne_zero hm0)]
          simp
      · rw [if_neg hrdiv]
    · rw [if_neg hd]
  have hpointZ_origin_eval : ∀ (t : Fin (r - 1)) (k : ℤ),
      (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩ : K)
          (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 • φZ i) =
        if (stride : ℤ) ∣ k then etaZ t (k / (stride : ℤ)) else 0 := by
    intro t k
    by_cases hd : (stride : ℤ) ∣ k
    · rw [if_pos hd]
      let j : ℤ := k / (stride : ℤ)
      have hterm : ∀ i : IZ,
          point (.inr ⟨i.1, t, i.2⟩ : K)
            (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 • φZ i =
          (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (etaZ t j) i.1) i.2 • φZ i := by
        intro i
        congr 1
        have hmem : (0 : N₁[X.over] × (Fin 3 → ℤ)) ∈ Wdeg := Wdeg.zero_mem
        have hpt : point (.inr ⟨i.1, t, i.2⟩ : K)
              (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 =
            (((UW0 (.inr ⟨i.1, t, i.2⟩ : K)).coeff (0 : ↥Wdeg)).coeff 0).coeff k := by
          dsimp only [point]
          rw [dif_pos hmem]
          rfl
        rw [hpt, hUW (.inr ⟨i.1, t, i.2⟩ : K) (0 : ↥Wdeg) 0 k, if_pos hd]
        have hUeq := congrArg (fun a : LaurentSeries ℂ => a.coeff j)
          (hU0origin (.inr ⟨i.1, t, i.2⟩ : K))
        exact hUeq.trans (htarget_center_origin t i j)
      simp_rw [hterm]
      exact (hbasis_sum_Z (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
        (etaZ t j))).trans (hpull_inv (etaZ t j))
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmem : (0 : N₁[X.over] × (Fin 3 → ℤ)) ∈ Wdeg := Wdeg.zero_mem
      have hpt : point (.inr ⟨i.1, t, i.2⟩ : K)
            (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 =
          (((UW0 (.inr ⟨i.1, t, i.2⟩ : K)).coeff (0 : ↥Wdeg)).coeff 0).coeff k := by
        dsimp only [point]
        rw [dif_pos hmem]
        rfl
      rw [hpt, hUW (.inr ⟨i.1, t, i.2⟩ : K) (0 : ↥Wdeg) 0 k, if_neg hd, zero_smul]
  have hτX_origin : ∀ k : ℤ, k ≤ 0 →
      τX (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0 := by
    intro k hk
    dsimp only [τX]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hpointX_origin_zero i k hk, zero_smul]
  have hshift_cast : ∀ t : Fin (r - 1),
      shiftZ t = (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ) := by
    intro t
    dsimp only [shiftZ]
    have hc : ((r : ℂ) - 1) = ((r - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      simp
    rw [hc]
  have hτZ_origin : ∀ (t : Fin (r - 1)) (k : ℤ), k ≤ 0 →
      τZ t (((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) 0 = 0 := by
    intro t k hk
    have hcenter_prim_zero : ∀ j : ℤ, j ≤ 0 → (P.center t).primary (0, j) 0 = 0 :=
      fun j hj => GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos
        X I r hr codimension g frame one P hP t j hj
    dsimp only [τZ]
    rw [hpointZ_origin_eval t k]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos (dvd_zero _)]
      have hdiv0 : 0 / (stride : ℤ) = 0 := Int.zero_ediv _
      have heta : etaZ t 0 = hjZ t := by
        dsimp only [etaZ]
        rw [if_pos rfl, hcenter_prim_zero 0 le_rfl, if_neg (by norm_num : (0 : ℤ) ≠ -1)]
        simp
      rw [hdiv0, heta]
      have hshift_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), (0 : ℤ)) : L) =
          (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0) := by
        intro hcond
        have hkval := congrArg (fun z : L => z.2) hcond.1
        have hne : (0 : ℤ) ≠ -(stride : ℤ) := by
          have := hstride_pos; linarith
        exact hne (by simpa using hkval)
      have hhj_cond : ((((0 : N₁[X.over] × (Fin 3 → ℤ)), (0 : ℤ)) : L) = 0 ∧
          (0 : K →₀ ℕ) = 0) := ⟨Prod.ext rfl rfl, rfl⟩
      rw [if_neg hshift_cond, if_pos hhj_cond]
      simp [hjZ]
    · by_cases hkneg : k = -(stride : ℤ)
      · subst hkneg
        rw [if_pos (dvd_neg.mpr dvd_rfl)]
        have hdivneg : (-(stride : ℤ)) / (stride : ℤ) = -1 := by
          rcases hstride_cases with h | h <;> norm_num [h]
        have heta : etaZ t (-1) = - shiftZ t := by
          dsimp only [etaZ]
          rw [if_neg (by norm_num : (-1 : ℤ) ≠ 0),
            hcenter_prim_zero (-1) (by norm_num), if_pos rfl]
          simp
        rw [hdivneg, heta]
        have hshift_cond : ((((0 : N₁[X.over] × (Fin 3 → ℤ)), (-(stride : ℤ))) : L) =
            (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0) := ⟨Prod.ext rfl rfl, rfl⟩
        have hhj_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), (-(stride : ℤ))) : L) = 0 ∧
            (0 : K →₀ ℕ) = 0) := by
          intro hcond
          have hkval : (-(stride : ℤ)) = 0 := congrArg (fun z : L => z.2) hcond.1
          have := hstride_pos; linarith
        rw [if_pos hshift_cond, if_neg hhj_cond, hshift_cast t]
        simp
      · have hkne0 : k ≠ 0 := hk0
        have hkneneg : k ≠ -(stride : ℤ) := hkneg
        by_cases hd : (stride : ℤ) ∣ k
        · rw [if_pos hd]
          let j : ℤ := k / (stride : ℤ)
          have hjle : j ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg hk hstride_pos
          have hjne0 : j ≠ 0 := by
            intro hj0
            apply hkne0
            have hk_eq : k = j * (stride : ℤ) := (Int.ediv_mul_cancel hd).symm
            rw [hj0, zero_mul] at hk_eq
            exact hk_eq
          have hjne1 : j ≠ -1 := by
            intro hj1
            apply hkneneg
            have hk_eq : k = j * (stride : ℤ) := (Int.ediv_mul_cancel hd).symm
            rw [hj1] at hk_eq
            simpa using hk_eq
          have heta : etaZ t j = 0 := by
            dsimp only [etaZ]
            rw [if_neg hjne0, hcenter_prim_zero j hjle, if_neg hjne1]
            simp
          rw [heta]
          have hshift_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) =
              (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0) := by
            intro hcond
            exact hkneneg (by simpa using congrArg (fun z : L => z.2) hcond.1)
          have hhj_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) = 0 ∧
              (0 : K →₀ ℕ) = 0) := by
            intro hcond
            exact hkne0 (by simpa using congrArg (fun z : L => z.2) hcond.1)
          rw [if_neg hshift_cond, if_neg hhj_cond]
          simp
        · rw [if_neg hd]
          have hshift_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) =
              (0, -(stride : ℤ)) ∧ (0 : K →₀ ℕ) = 0) := by
            intro hcond
            exact hkneneg (by simpa using congrArg (fun z : L => z.2) hcond.1)
          have hhj_cond : ¬ ((((0 : N₁[X.over] × (Fin 3 → ℤ)), k) : L) = 0 ∧
              (0 : K →₀ ℕ) = 0) := by
            intro hcond
            exact hkne0 (by simpa using congrArg (fun z : L => z.2) hcond.1)
          rw [if_neg hshift_cond, if_neg hhj_cond]
          simp
  exact ⟨hU0, hτX_origin, hτZ_origin, hparityY, hparityX, hparityZ⟩

end HodgeAtoms
