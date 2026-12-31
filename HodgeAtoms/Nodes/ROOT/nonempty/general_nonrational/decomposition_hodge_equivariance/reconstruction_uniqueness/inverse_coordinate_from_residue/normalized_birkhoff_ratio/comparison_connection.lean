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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_finiteness_fin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor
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
theorem iritaniActualComparison_connection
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
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ));
    ∀ {nY nX nZ : ℕ} (cY : Module.Basis (Fin nY) ℂ HY) (cX : Module.Basis (Fin nX) ℂ HX)
      (cZ : Module.Basis (Fin nZ) ℂ HZ) (dY : Fin nY → ℕ) (dX : Fin nX → ℕ) (dZ : Fin nZ → ℕ),
    (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) → (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) →
    (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) →
    ∀ (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY) (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX)
      (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
    OrdinaryFundamentalSolutionInputs Xt BY corY → OrdinaryFundamentalSolutionInputs X BX corX →
    OrdinaryFundamentalSolutionInputs cn.1 BZ corZ →
    (∀ a j l m,
      bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX (vX j) a l m =
        imageX (bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a) l m ∧
      ∀ t, bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ t) (vZ t j) a l m =
        imageZ t (bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a) l m) ∧
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
      (∀ k, wt ((0, Pi.single 2 k), 0) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∀ j l m,
      divisorVPrime X deg exX (fun _ => 1) cX dX BX corX wt ξX τX (vX j) l m =
        imageX (divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)) l m ∧
      ∀ t, divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (vZ t j) l m =
        imageZ t (divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)) l m := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ
  obtain ⟨hU0, hτX_origin, hτZ_origin, hparityY, hparityX, hparityZ⟩ :=
    comparison_finiteness_origin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
  obtain ⟨hfinY, hfinX, hfinZ⟩ :=
    comparison_finiteness_fin X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
      hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
      hU0 hτX_origin hτZ_origin
  intro nY nX nZ cY cX cZ dY dX dZ hcY hcX hcZ BY BX BZ corY corX corZ hInY hInX hInZ
  /- The family extended by zero off the image of the variable embedding, applied at an image
  monomial. -/
  have ifext_mapDomain {K J : Type} [LinearOrder J] {L : Type} [AddCommGroup L] {M : Type} [Zero M]
      (f : K ↪ J) (F : L → (K →₀ ℕ) → M) (l : L) (m : K →₀ ℕ) :
      (if Finsupp.mapDomain f
          (Finsupp.comapDomain f (Finsupp.mapDomain f m) f.injective.injOn) = Finsupp.mapDomain f m
        then F l (Finsupp.comapDomain f (Finsupp.mapDomain f m) f.injective.injOn) else 0) =
        F l m := by
    rw [Finsupp.comapDomain_mapDomain _ f.injective m, ite_eq_left rfl]

  /- The family extended by zero off the image of the variable embedding vanishes at a monomial
  outside the image. -/
  have ifext_of_notMem {K J : Type} [LinearOrder J] {L : Type} [AddCommGroup L] {M : Type} [Zero M]
      (f : K ↪ J) (F : L → (K →₀ ℕ) → M) (l : L) (n : J →₀ ℕ)
      (hn : ¬ ∃ m, Finsupp.mapDomain f m = n) :
      (if Finsupp.mapDomain f (n.comapDomain f f.injective.injOn) = n
        then F l (n.comapDomain f f.injective.injOn) else 0) = 0 := by
    by_cases h : Finsupp.mapDomain f (n.comapDomain f f.injective.injOn) = n
    · exact absurd ⟨n.comapDomain f f.injective.injOn, h⟩ hn
    · rw [ite_eq_right h]
  have imageX_congr {w w' : L → (K →₀ ℕ) → Polynomial HY} (hww : ∀ l m, w l m = w' l m) :
      ∀ l m, imageX w l m = imageX w' l m := by
    intro l m
    rw [show w = w' from funext fun l => funext (hww l)]
  have imageZ_congr {t : Fin (r - 1)} {w w' : L → (K →₀ ℕ) → Polynomial HY}
      (hww : ∀ l m, w l m = w' l m) :
      ∀ l m, imageZ t w l m = imageZ t w' l m := by
    intro l m
    rw [show w = w' from funext fun l => funext (hww l)]
  constructor
  · obtain ⟨J, hlinJ, inc, degJ, hmono, hoddJ,
      nY', nX', nZ', cY', cX', cZ', dY', dX', dZ', BY', BX', BZ', corY', corX', corZ',
      hcY', hcX', hcZ', hInY', hInX', hInZ', hBulk⟩ :=
      iritaniActualComparison_connection_bulk X I r hr codimension g ampleX ampleW h bX bZ
        hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ
        hAθ hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
    letI := hlinJ
    have himgY : ∀ (j a : K) (l : L) (m : K →₀ ℕ),
        bulkVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY'
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (inc a) l (Finsupp.mapDomain inc m) =
          bulkVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' τY (unitColumn j) a l m :=
      fun j a l m =>
        (connection_reindex Xt inc hmono deg degJ hoddJ exY (fun _ => 1) cY' dY' BY' corY' hInY' τY
          (unitColumn j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc τY)
          (ifext_of_notMem inc τY)
          (ifext_mapDomain inc (unitColumn j))
          (ifext_of_notMem inc (unitColumn j)) l m).1 a
    have himgX : ∀ (j : K) (a : K) (l : L) (m : K →₀ ℕ),
        bulkVPrime X degJ exX (fun _ => 1) cX' dX' BX' corX'
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (inc a) l (Finsupp.mapDomain inc m) =
          bulkVPrime X deg exX (fun _ => 1) cX' dX' BX' corX' τX (vX j) a l m :=
      fun j a l m =>
        (connection_reindex X inc hmono deg degJ hoddJ exX (fun _ => 1) cX' dX' BX' corX' hInX' τX
          (vX j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc τX)
          (ifext_of_notMem inc τX)
          (ifext_mapDomain inc (vX j))
          (ifext_of_notMem inc (vX j)) l m).1 a
    have himgZ : ∀ (t : Fin (r - 1)) (j : K) (a : K) (l : L) (m : K →₀ ℕ),
        bulkVPrime cn.1 degJ exZ (chZ t) cZ' dZ' BZ' corZ'
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (τZ t) l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vZ t j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (inc a) l (Finsupp.mapDomain inc m) =
          bulkVPrime cn.1 deg exZ (chZ t) cZ' dZ' BZ' corZ' (τZ t) (vZ t j) a l m :=
      fun t j a l m =>
        (connection_reindex cn.1 inc hmono deg degJ hoddJ exZ (chZ t) cZ' dZ' BZ' corZ' hInZ'
          (τZ t) (vZ t j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (τZ t) l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vZ t j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc (τZ t))
          (ifext_of_notMem inc (τZ t))
          (ifext_mapDomain inc (vZ t j))
          (ifext_of_notMem inc (vZ t j)) l m).1 a
    intro a j l m
    refine ⟨?_, fun t => ?_⟩
    · calc bulkVPrime X deg exX (fun _ => 1) cX dX BX corX τX (vX j) a l m
          = bulkVPrime X deg exX (fun _ => 1) cX' dX' BX' corX' τX (vX j) a l m :=
            (connection_basis_independent X deg exX (fun _ => 1) cX cX' dX hcX dX' hcX'
              BX BX' corX corX' hInX hInX' τX hparityX (vX j) (hfinX j) l m).1 a
        _ = bulkVPrime X degJ exX (fun _ => 1) cX' dX' BX' corX'
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
              (inc a) l (Finsupp.mapDomain inc m) :=
            himgX j a l m |>.symm
        _ = imageX (fun l' m' => bulkVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY'
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
              (inc a) l' (Finsupp.mapDomain inc m')) l m := (hBulk a j l m).1
        _ = imageX (fun l' m' => bulkVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' τY
              (unitColumn j) a l' m') l m :=
            imageX_congr (fun l' m' => himgY j a l' m') l m
        _ = imageX (bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a) l m :=
            imageX_congr (fun l' m' =>
              ((connection_basis_independent Xt deg exY (fun _ => 1) cY cY' dY hcY dY' hcY'
                BY BY' corY corY' hInY hInY' τY hparityY (unitColumn j) (hfinY j) l' m').1 a).symm)
              l m
    · calc bulkVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ (τZ t) (vZ t j) a l m
          = bulkVPrime cn.1 deg exZ (chZ t) cZ' dZ' BZ' corZ' (τZ t) (vZ t j) a l m :=
            (connection_basis_independent cn.1 deg exZ (chZ t) cZ cZ' dZ hcZ dZ' hcZ'
              BZ BZ' corZ corZ' hInZ hInZ' (τZ t) (hparityZ t) (vZ t j) (hfinZ t j) l m).1 a
        _ = bulkVPrime cn.1 degJ exZ (chZ t) cZ' dZ' BZ' corZ'
              (fun l' n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n
                then (τZ t) l' (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l' n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n
                then (vZ t j) l' (n.comapDomain inc inc.injective.injOn) else 0)
              (inc a) l (Finsupp.mapDomain inc m) :=
            himgZ t j a l m |>.symm
        _ = imageZ t (fun l' m' => bulkVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY'
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
              (inc a) l' (Finsupp.mapDomain inc m')) l m := (hBulk a j l m).2 t
        _ = imageZ t (fun l' m' => bulkVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' τY
              (unitColumn j) a l' m') l m :=
            imageZ_congr (fun l' m' => himgY j a l' m') l m
        _ = imageZ t (bulkVPrime Xt deg exY (fun _ => 1) cY dY BY corY τY (unitColumn j) a)
              l m :=
            imageZ_congr (fun l' m' =>
              ((connection_basis_independent Xt deg exY (fun _ => 1) cY cY' dY hcY dY' hcY'
                BY BY' corY corY' hInY hInY' τY hparityY (unitColumn j) (hfinY j) l' m').1 a).symm)
              l m
  · obtain ⟨J, hlinJ, inc, degJ, hmono, hoddJ,
      nY', nX', nZ', cY', cX', cZ', dY', dX', dZ', BY', BX', BZ', corY', corX', corZ',
      hcY', hcX', hcZ', hInY', hInX', hInZ', hDiv⟩ :=
      iritaniActualComparison_connection_divisor X I r hr codimension g ampleX ampleW h bX bZ
        hUnitX hUnitZ frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ
        hAθ hΦinl hΦinr hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
    letI := hlinJ
    have himgDivY : ∀ (j : K) (l : L) (m : K →₀ ℕ) (wt : L →+ ℂ) (D : HY),
        divisorVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY' wt D
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
          l (Finsupp.mapDomain inc m) =
          divisorVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' wt D τY (unitColumn j) l m :=
      fun j l m wt D =>
        (connection_reindex Xt inc hmono deg degJ hoddJ exY (fun _ => 1) cY' dY' BY' corY' hInY'
          τY (unitColumn j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc τY)
          (ifext_of_notMem inc τY)
          (ifext_mapDomain inc (unitColumn j))
          (ifext_of_notMem inc (unitColumn j)) l m).2 wt D
    have himgDivX : ∀ (j : K) (l : L) (m : K →₀ ℕ) (wt : L →+ ℂ) (D : HX),
        divisorVPrime X degJ exX (fun _ => 1) cX' dX' BX' corX' wt D
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
          l (Finsupp.mapDomain inc m) =
          divisorVPrime X deg exX (fun _ => 1) cX' dX' BX' corX' wt D τX (vX j) l m :=
      fun j l m wt D =>
        (connection_reindex X inc hmono deg degJ hoddJ exX (fun _ => 1) cX' dX' BX' corX' hInX'
          τX (vX j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc τX)
          (ifext_of_notMem inc τX)
          (ifext_mapDomain inc (vX j))
          (ifext_of_notMem inc (vX j)) l m).2 wt D
    have himgDivZ : ∀ (t : Fin (r - 1)) (j : K) (l : L) (m : K →₀ ℕ) (wt : L →+ ℂ) (D : HZ),
        divisorVPrime cn.1 degJ exZ (chZ t) cZ' dZ' BZ' corZ' wt D
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (τZ t) l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vZ t j) l (n.comapDomain inc inc.injective.injOn) else 0)
          l (Finsupp.mapDomain inc m) =
          divisorVPrime cn.1 deg exZ (chZ t) cZ' dZ' BZ' corZ' wt D (τZ t) (vZ t j) l m :=
      fun t j l m wt D =>
        (connection_reindex cn.1 inc hmono deg degJ hoddJ exZ (chZ t) cZ' dZ' BZ' corZ' hInZ'
          (τZ t) (vZ t j)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (τZ t) l (n.comapDomain inc inc.injective.injOn) else 0)
          (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vZ t j) l (n.comapDomain inc inc.injective.injOn) else 0)
          (ifext_mapDomain inc (τZ t))
          (ifext_of_notMem inc (τZ t))
          (ifext_mapDomain inc (vZ t j))
          (ifext_of_notMem inc (vZ t j)) l m).2 wt D
    intro ξ χ hχ wt hwt1 hwt2 hwt3
    intro ξX ξY ξZ
    have hDiv' := hDiv ξ χ hχ wt hwt1 hwt2 hwt3
    have hξX : ∃ x, ξX = DirectSum.of _ 2 x := ⟨ξ, rfl⟩
    have hξY : ∃ z, ξY = DirectSum.of _ 2 z :=
      ⟨_, ordinaryCohomologyPullback_of
        (Point.continuousMap (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) 2 ξ⟩
    have hξZ : ∃ z, ξZ = DirectSum.of _ 2 z := by
      obtain ⟨z₁, h1⟩ : ∃ z, ordinaryCohomologyPullback ℂ
          (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))
          (DirectSum.of _ 2 ξ) = DirectSum.of _ 2 z :=
        ⟨_, ordinaryCohomologyPullback_of _ 2 ξ⟩
      obtain ⟨z₂, h2⟩ : ∃ z, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of _ 2 z₁) = DirectSum.of _ 2 z :=
        ⟨_, ordinaryCohomologyPullback_of _ 2 z₁⟩
      refine ⟨z₂, ?_⟩
      show ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (ordinaryCohomologyPullback ℂ (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))
            (DirectSum.of _ 2 ξ)) = DirectSum.of _ 2 z₂
      rw [h1, h2]
    intro j l m
    refine ⟨?_, fun t => ?_⟩
    · calc divisorVPrime X deg exX (fun _ => 1) cX dX BX corX wt ξX τX (vX j) l m
          = divisorVPrime X deg exX (fun _ => 1) cX' dX' BX' corX' wt ξX τX (vX j) l m :=
            (connection_basis_independent X deg exX (fun _ => 1) cX cX' dX hcX dX' hcX'
              BX BX' corX corX' hInX hInX' τX hparityX (vX j) (hfinX j) l m).2 wt ξX hξX
        _ = divisorVPrime X degJ exX (fun _ => 1) cX' dX' BX' corX' wt ξX
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τX l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (vX j) l (n.comapDomain inc inc.injective.injOn) else 0)
              l (Finsupp.mapDomain inc m) :=
            himgDivX j l m wt ξX |>.symm
        _ = imageX (fun l' m' => divisorVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY' wt ξY
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
              l' (Finsupp.mapDomain inc m')) l m := (hDiv' j l m).1
        _ = imageX (fun l' m' => divisorVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' wt ξY τY
              (unitColumn j) l' m') l m :=
            imageX_congr (fun l' m' => himgDivY j l' m' wt ξY) l m
        _ = imageX (divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j))
              l m :=
            imageX_congr (fun l' m' =>
              ((connection_basis_independent Xt deg exY (fun _ => 1) cY cY' dY hcY dY' hcY'
                BY BY' corY corY' hInY hInY' τY hparityY (unitColumn j) (hfinY j) l' m').2
                  wt ξY hξY).symm) l m
    · calc divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (vZ t j) l m
          = divisorVPrime cn.1 deg exZ (chZ t) cZ' dZ' BZ' corZ' wt ξZ (τZ t) (vZ t j) l m :=
            (connection_basis_independent cn.1 deg exZ (chZ t) cZ cZ' dZ hcZ dZ' hcZ'
              BZ BZ' corZ corZ' hInZ hInZ' (τZ t) (hparityZ t) (vZ t j) (hfinZ t j) l m).2 wt ξZ
                hξZ
        _ = divisorVPrime cn.1 degJ exZ (chZ t) cZ' dZ' BZ' corZ' wt ξZ
              (fun l' n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n
                then (τZ t) l' (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l' n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n
                then (vZ t j) l' (n.comapDomain inc inc.injective.injOn) else 0)
              l (Finsupp.mapDomain inc m) :=
            himgDivZ t j l m wt ξZ |>.symm
        _ = imageZ t (fun l' m' => divisorVPrime Xt degJ exY (fun _ => 1) cY' dY' BY' corY' wt ξY
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then τY l (n.comapDomain inc inc.injective.injOn) else 0)
              (fun l n => if Finsupp.mapDomain inc (n.comapDomain inc inc.injective.injOn) = n then (unitColumn j) l (n.comapDomain inc inc.injective.injOn) else 0)
              l' (Finsupp.mapDomain inc m')) l m := (hDiv' j l m).2 t
        _ = imageZ t (fun l' m' => divisorVPrime Xt deg exY (fun _ => 1) cY' dY' BY' corY' wt ξY τY
              (unitColumn j) l' m') l m :=
            imageZ_congr (fun l' m' => himgDivY j l' m' wt ξY) l m
        _ = imageZ t
              (divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j))
              l m :=
            imageZ_congr (fun l' m' =>
              ((connection_basis_independent Xt deg exY (fun _ => 1) cY cY' dY hcY dY' hcY'
                BY BY' corY corY' hInY hInY' τY hparityY (unitColumn j) (hfinY j) l' m').2
                  wt ξY hξY).symm) l m

end HodgeAtoms
