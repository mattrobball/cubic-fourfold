module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.comparison_bulk_source_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_point_subst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.comparison_divisor_blowup_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.comparison_divisor_branch_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.comparison_divisor_source_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.matrixCurveWeight_conjugate_chain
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

/-- Comparison of the divisor connection on the embedded slice for a choice of homogeneous bases. -/
theorem iritaniActualComparison_connection_divisor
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
    ∃ (J : Type) (_ : LinearOrder J) (inc : K ↪ J) (degJ : J → ℤ),
    StrictMono inc ∧ (∀ k, Odd (degJ (inc k)) ↔ Odd (deg k)) ∧
    ∃ (nY nX nZ : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (cX : Module.Basis (Fin nX) ℂ HX)
      (cZ : Module.Basis (Fin nZ) ℂ HZ) (dY : Fin nY → ℕ) (dX : Fin nX → ℕ) (dZ : Fin nZ → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY) (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX)
      (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
    (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) ∧ (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) ∧
    (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) ∧
    OrdinaryFundamentalSolutionInputs Xt BY corY ∧ OrdinaryFundamentalSolutionInputs X BX corX ∧
    OrdinaryFundamentalSolutionInputs cn.1 BZ corZ ∧
    -- families in the variables `K` read as families in the variables `J`
    let onSlice (n : J →₀ ℕ) : K →₀ ℕ := n.comapDomain inc inc.injective.injOn
    let extY (F : L → (K →₀ ℕ) → HY) (l : L) (n : J →₀ ℕ) : HY :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
    let extX (F : L → (K →₀ ℕ) → HX) (l : L) (n : J →₀ ℕ) : HX :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
    let extZ (F : L → (K →₀ ℕ) → HZ) (l : L) (n : J →₀ ℕ) : HZ :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
    let extPY (F : L → (K →₀ ℕ) → Polynomial HY) (l : L) (n : J →₀ ℕ) : Polynomial HY :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
    let extPX (F : L → (K →₀ ℕ) → Polynomial HX) (l : L) (n : J →₀ ℕ) : Polynomial HX :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
    let extPZ (F : L → (K →₀ ℕ) → Polynomial HZ) (l : L) (n : J →₀ ℕ) : Polynomial HZ :=
      if Finsupp.mapDomain inc (onSlice n) = n then F l (onSlice n) else 0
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
    let sourceDiv (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      divisorVPrime Xt degJ exY (fun _ => 1) cY dY BY corY wt ξY (extY τY) (extPY (unitColumn j)) l
        (Finsupp.mapDomain inc m)
    ∀ j l m,
      divisorVPrime X degJ exX (fun _ => 1) cX dX BX corX wt ξX (extX τX) (extPX (vX j)) l
          (Finsupp.mapDomain inc m) = imageX (sourceDiv j) l m ∧
      ∀ t, divisorVPrime cn.1 degJ exZ (chZ t) cZ dZ BZ corZ wt ξZ (extZ (τZ t)) (extPZ (vZ t j)) l
          (Finsupp.mapDomain inc m) = imageZ t (sourceDiv j) l m := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ
  intro sign imageX imageZ unitColumn exY exX exZ chZ
  obtain ⟨σ, y, y', x, x', z, z', hσ, hzero, hpar, hy, hy', hyy, hx, hx', hxx, hz, hz', hzz⟩ :=
    iritaniComparison_slice_point_subst X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hXt Tθ Vθ V0 U0 UW0 hTθ hAdmissibleθ adm nsub hUW
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  let R := LaurentSeries (LaurentPolynomial ℂ)
  obtain ⟨D, hD, _⟩ := exists_novikovLeftDeriv (A := R) p eW hen.1 hen.2
  let der (a : K) (M : Matrix K K RW) : Matrix K K RW :=
    fun i j => (if p a = 1 ∧ p i = 1 then (-1 : ℤˣ) else 1) •
      ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : R) • D a (M i j))
  obtain ⟨nY, cY, dY, BY, corY, hcY, hiY, MY, hMY, hdivY⟩ :=
    comparison_divisor_blowup_action X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
    hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
      D hD σ hσ hzero hpar y y' hy hy' hyy
  obtain ⟨nX, nZ, cX, cZ, dX, dZ, BX, BZ, corX, corZ, hcX, hcZ, hiX, hiZ,
      MF, hMX, hMZ, hdivF⟩ :=
    comparison_divisor_branch_action X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
    hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
      D hD σ hσ hzero hpar x x' z z' hx hx' hxx hz hz' hzz
  let AY (a : K) := der a Aθ + MY a * Aθ
  obtain ⟨hpa, hpf, hframe⟩ := comparison_bulk_source_frame X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
    hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
    nY cY dY BY corY hcY hiY nX nZ cX cZ dX dZ BX BZ corX corZ hcX hcZ hiX hiZ
    AY (fun a => der a Φθ + MF a * Φθ) hMY hMX hMZ
  let H (a : K) := Ring.inverse Aθ * AY a
  have ha (a : K) : der a Aθ + MY a * Aθ = Aθ * H a := by
    change AY a = Aθ * (Ring.inverse Aθ * AY a)
    exact (Matrix.one_mul (AY a)).symm.trans
      ((congrArg (fun M : Matrix K K RW => M * AY a)
        (Ring.mul_inverse_cancel Aθ hIsUnit).symm).trans
          (Matrix.mul_assoc Aθ (Ring.inverse Aθ) (AY a)))
  have hf (a : K) : der a Φθ + MF a * Φθ = Φθ * H a := by
    exact (hframe a).trans (Matrix.mul_assoc Φθ (Ring.inverse Aθ) (AY a))
  refine ⟨K, inferInstance, Function.Embedding.refl K, deg, fun _ _ h => h, fun _ => Iff.rfl,
    nY, nX, nZ, cY, cX, cZ, dY, dX, dZ, BY, BX, BZ, corY, corX, corZ,
    hcY, hcX, hcZ, hiY, hiX, hiZ, ?_⟩
  intro onSlice extY extX extZ extPY extPX extPZ ξ χ hχ wt hwt hk haux ξX ξY ξZ sourceDiv j l m
  let curveWt : Wdeg →+ ℂ :=
    { toFun := fun d => wt (d.val, 0)
      map_zero' := wt.map_zero
      map_add' := fun a b => by
        change wt (a.val + b.val, 0) = wt (a.val, 0) + wt (b.val, 0)
        rw [← map_add]
        exact congrArg wt (Prod.ext rfl (zero_add (0 : ℤ)).symm) }
  let coeffEmb : ℂ →+* R :=
    (HahnSeries.C : LaurentPolynomial ℂ →+* R).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
  let E (M : Matrix K K RW) : Matrix K K RW :=
    fun i j => (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) : R) • DcurveWt (M i j)
  obtain ⟨NY,hNY,hright⟩ := hdivY ξ χ hχ wt hwt hk haux curveWt (fun _ => rfl)
  obtain ⟨NF,hNX,hNZ,hleft⟩ := hdivF ξ χ hχ wt hwt hk haux curveWt (fun _ => rfl)
  let AYd := E Aθ + NY * Aθ
  have hdiv := comparison_divisor_source_frame X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr
    hIsUnit hSubLoop V0 U0 UW0 adm nsub hUW vX vZ hvX hvZ
    nY cY dY BY corY hcY hiY nX nZ cX cZ dX dZ BX BZ corX corZ hcX hcZ hiX hiZ
    ξ χ hχ wt hwt hk haux AYd (E Φθ + NF * Φθ) hNY hNX hNZ
  let Hd := Ring.inverse Aθ * AYd
  have hda : E Aθ + NY * Aθ = Aθ * Hd := by
    exact (Matrix.one_mul AYd).symm.trans
      ((congrArg (fun M : Matrix K K RW => M * AYd)
        (Ring.mul_inverse_cancel Aθ hIsUnit).symm).trans
          (Matrix.mul_assoc Aθ (Ring.inverse Aθ) AYd))
  have hdf : E Φθ + NF * Φθ = Φθ * Hd :=
    hdiv.trans (Matrix.mul_assoc Φθ (Ring.inverse Aθ) AYd)
  have hmatrix := matrixCurveWeight_conjugate_chain (K := K) p eW hen.1 hen.2 curveWt Vθ
    hzero hpar σ hσ D hD Aθ Φθ ΨW
  have hdecK : (fun a b : K => LinearOrder.toDecidableEq a b) = (inferInstance : DecidableEq K) :=
    Subsingleton.elim _ _
  rw [hdecK] at hmatrix
  obtain ⟨W, hW, hpW, hchain⟩ := hmatrix hIsUnit hpa hpf hSubLoop NY NF Hd MY MF H hda hdf ha hf
  have hrw := hright W hW hpW
  have hlw := hleft W hW hpW
  have hon (u : K →₀ ℕ) : onSlice u = u := by
    ext i
    exact Finsupp.comapDomain_apply _ _ _ _
  have hmap (u : K →₀ ℕ) : Finsupp.mapDomain (Function.Embedding.refl K) u = u :=
    Finsupp.mapDomain_id
  dsimp only [sourceDiv, extY, extX, extZ, extPY, extPX, extPZ]
  simp only [hon, hmap, ite_true]
  constructor
  · apply Polynomial.ext
    intro n
    have he := (hlw j l m n).1
    dsimp only at he hchain
    rw [hchain] at he
    exact he.trans (hrw j l m n).1.symm
  · intro t
    apply Polynomial.ext
    intro n
    have he := (hlw j l m n).2 t
    dsimp only at he hchain
    rw [hchain] at he
    exact he.trans ((hrw j l m n).2 t).symm

end HodgeAtoms
