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
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_loop_origin_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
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

/-- The leading center column of the base unit column: the coefficients of `vZ` along the base
unit class at bulk monomial zero and loop exponent at most `centerAmplitudePower r hr` vanish
except the top one, which is `qAmplitude r * qPhase r t` times the unit of the center
cohomology. -/
theorem comparisonCurveSupport_leadingZ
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
    (∀ i j, ((ΨW i j).coeff 0).coeff 0 = ((Φθ i j).coeff 0).coeff 0) →
    ∀ i₀ : ιX 0, bX 0 i₀ = unitClass (TopCat.of (ComplexPoint X.over)) →
      ∀ t : Fin (r - 1), ∀ k : ℤ, k ≤ centerAmplitudePower r hr →
        vZ t (.inl ⟨(0 : ℕ), i₀⟩) ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) (0 : K →₀ ℕ) =
          if k = centerAmplitudePower r hr then
            Polynomial.C (((qAmplitude r : ℂ) * qPhase r t.val) • 1) else 0 := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride ex S₀W RW coefW sgn L HX HY HZ φX φZ
  intro hXt A B C Aθ Φθ ΨW Tθ Vθ hcols hTθ hAdmissibleθ hAθ hΦinl hΦinr hIsUnit hSubLoop
  intro chow rationalize cl mk V0 U0 UW0 adm nsub
  intro hUW point τY τX τZ entry
  intro vX vZ hvX hvZ
  intro hOrigin i₀ hi₀ t k hk
  classical
  have hstride : 0 < (ramification_index.ramificationIndex (r : ℤ)
      (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) := by
    have h1 : (0 : ℤ) < (r : ℤ) - 1 := by omega
    rw [ramificationIndex_natCast]
    split_ifs
    · rw [Int.ediv_self h1.ne']
      exact one_pos
    · rw [Int.mul_ediv_cancel _ h1.ne']
      exact two_pos
  have hklt : k < centerAmplitudePower r hr +
      (ramification_index.ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) /
        ((r : ℤ) - 1) := by
    omega
  obtain ⟨mapsH, wordH, hmapsH, hwordH, hcols3⟩ :=
    (iritaniFiniteSliceComparisonColumns_iff X I r hr codimension g ampleW h bX bZ
      hUnitX hUnitZ frame P A B C).mp hcols
  have hcenter_one :
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over))
          (DirectSum.of _ (0 : ℕ) (bX 0 i₀))) = 1 := by
    have hφ1 : (DirectSum.of _ (0 : ℕ) (bX 0 i₀) : HX) = 1 := by
      rw [one_ordinaryCohomologyRing (ComplexPoint X.over)]
      exact congrArg (DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0)
        (hi₀.trans (TopCat.singularCohomologyZeroOne_def _).symm)
    rw [hφ1]
    simp only [map_one]
  have hBC := (fourierBCInitialColumns X I r hr codimension g ampleW h bX bZ
    hUnitX hUnitZ frame one hOne P hP mapsH wordH hmapsH hwordH).2.2.1 t ⟨(0 : ℕ), i₀⟩ k hklt
  rw [hcenter_one] at hBC
  have hCformula := (hcols3 (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).2.2 t
  rw [finiteSliceRestrictionCoefficient_zero] at hCformula
  have hCval : C t (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k =
      if k = centerAmplitudePower r hr then
        Polynomial.C (((qAmplitude r : ℂ) * qPhase r t.val) • (1 : HZ)) else 0 := by
    rw [hCformula]
    exact hBC
  refine Polynomial.ext fun n => ?_
  let x : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
    (C t (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k).coeff n
  let u : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
    ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x
  have hRHS : (if k = centerAmplitudePower r hr then
      Polynomial.C (((qAmplitude r : ℂ) * qPhase r t.val) • (1 : HZ)) else 0).coeff n = x := by
    rw [← hCval]
  have hpull_inv_id (y : OrdinaryCohomologyRing
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y = y := by
    have h := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).1
    refine Eq.trans ?_ (ordinaryCohomologyPullback_id_apply (X := TopCat.of
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) y)
    exact congrArg (fun f : TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ⟶
      TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) =>
        ordinaryCohomologyPullback ℂ f.hom y) h
  have hpull_both (y : OrdinaryCohomologyRing
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) = y := by
    rw [hpull_inv_id y]
    exact masterCenterNormalData_pullback_apply X I r hr codimension y
  have hrecon : (∑ i : Σ d, ιZ d, ((bZ i.1).repr (u i.1)) i.2 •
      (DirectSum.of _ i.1 (bZ i.1 i.2) :
        OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) = u := by
    classical
    haveI : ∀ q : ℕ, Fintype (ιZ q) := fun q =>
      Fintype.ofInjective (fun m : ιZ q => (⟨q, m⟩ : Σ d, ιZ d))
        (fun a b h => by cases h; rfl)
    let s : Finset ℕ := (Finset.univ : Finset (Σ d, ιZ d)).image Sigma.fst
    have hs : (Finset.univ : Finset (Σ d, ιZ d)) =
        s.sigma (fun d => (Finset.univ : Finset (ιZ d))) := by
      ext x
      constructor
      · intro _
        refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      · intro _
        exact Finset.mem_univ x
    have hinner (d : ℕ) :
        (∑ m : ιZ d, ((bZ d).repr (u d)) m •
          (DirectSum.of _ d (bZ d m) :
            OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) =
          (DirectSum.of _ d (u d) :
            OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
      calc
        (∑ m : ιZ d, ((bZ d).repr (u d)) m •
            (DirectSum.of _ d (bZ d m) :
              OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ))
            = ∑ m : ιZ d, (DirectSum.of _ d (((bZ d).repr (u d)) m • bZ d m) :
                OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
              apply Finset.sum_congr rfl
              intro m _
              rw [← DirectSum.of_smul]
        _ = (DirectSum.of _ d (∑ m : ιZ d, ((bZ d).repr (u d)) m • bZ d m) :
              OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
              rw [map_sum]
        _ = (DirectSum.of _ d (u d) :
              OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
              rw [Module.Basis.sum_repr (bZ d) (u d)]
    rw [show (∑ i : Σ d, ιZ d, ((bZ i.1).repr (u i.1)) i.2 •
        (DirectSum.of _ i.1 (bZ i.1 i.2) :
          OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) =
        ∑ i ∈ s.sigma (fun d => (Finset.univ : Finset (ιZ d))),
          (((bZ i.1).repr (u i.1)) i.2 • (DirectSum.of _ i.1 (bZ i.1 i.2) :
            OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) from by rw [hs]]
    rw [Finset.sum_sigma]
    calc
      (∑ d ∈ s, ∑ m : ιZ d, ((bZ d).repr (u d)) m •
          (DirectSum.of _ d (bZ d m) :
            OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ))
          = ∑ d ∈ s, (DirectSum.of _ d (u d) :
              OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
            apply Finset.sum_congr rfl
            intro d _
            exact hinner d
      _ = ∑ d ∈ u.support, (DirectSum.of _ d (u d) :
              OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) := by
            refine (Finset.sum_subset ?_ ?_).symm
            · intro d hd
              have hne : u d ≠ 0 := DFinsupp.mem_support_iff.mp hd
              by_contra hds
              haveI : IsEmpty (ιZ d) :=
                ⟨fun m => hds (Finset.mem_image.mpr ⟨⟨d, m⟩, Finset.mem_univ _, rfl⟩)⟩
              have h0 : u d = 0 := by
                have h := (Module.Basis.sum_repr (bZ d) (u d)).symm
                rw [Finset.univ_eq_empty, Finset.sum_empty] at h
                exact h
              exact hne h0
            · intro d _ hd
              have h0 : u d = 0 := DFinsupp.notMem_support_iff.mp hd
              rw [h0]
              simp
      _ = u := DirectSum.sum_support_of u
  have hpull_sum : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (∑ i : Σ d, ιZ d, ((bZ i.1).repr (u i.1)) i.2 •
        (DirectSum.of _ i.1 (bZ i.1 i.2) :
          OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) =
      ∑ i : IZ, ((bZ i.1).repr (u i.1)) i.2 • φZ i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hsum : (∑ i : IZ, ((bZ i.1).repr (u i.1)) i.2 • φZ i) = x := by
    rw [← hpull_sum, hrecon]
    exact hpull_both x
  rw [hvZ t (.inl ⟨(0 : ℕ), i₀⟩) ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) (0 : K →₀ ℕ) n]
  rw [hRHS]
  have hentry (i : IZ) :
      entry (.inr ⟨i.1, t, i.2⟩) (.inl ⟨(0 : ℕ), i₀⟩) i.1
        ((0 : N₁[X.over] × (Fin 3 → ℤ)), k) (0 : K →₀ ℕ) n =
      ((bZ i.1).repr (u i.1)) i.2 := by
    show (if hl : ((0 : N₁[X.over] × (Fin 3 → ℤ))) ∈ Wdeg then
        sgn (0 : K →₀ ℕ) i.1 *
          coefW (ΨW (.inr ⟨i.1, t, i.2⟩) (.inl ⟨(0 : ℕ), i₀⟩))
            ⟨(0 : N₁[X.over] × (Fin 3 → ℤ)), hl⟩ (0 : K →₀ ℕ) k n
        else 0) = _
    have hmem : ((0 : N₁[X.over] × (Fin 3 → ℤ))) ∈ Wdeg := by
      simpa using AddSubmonoid.zero_mem Wdeg
    rw [dif_pos hmem]
    have hsgn0 : sgn (0 : K →₀ ℕ) i.1 = 1 := by
      show (-1 : ℂ) ^ (TauCeti.oddDegree p 0 * i.1) = 1
      rw [map_zero, zero_mul, pow_zero]
    rw [hsgn0, one_mul]
    have hsub : (⟨(0 : N₁[X.over] × (Fin 3 → ℤ)), hmem⟩ : Wdeg) = 0 := by
      exact Subtype.ext rfl
    rw [hsub]
    have hcoefW_orig : coefW (ΨW (.inr ⟨i.1, t, i.2⟩) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 k n =
        coefW (Φθ (.inr ⟨i.1, t, i.2⟩) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 k n := by
      exact congrArg (fun a : LaurentSeries (LaurentPolynomial ℂ) =>
        (a.coeff k).coeff (n : ℤ)) (hOrigin (.inr ⟨i.1, t, i.2⟩) (.inl ⟨(0 : ℕ), i₀⟩))
    rw [hcoefW_orig]
    have hPhi := hΦinr t i (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) k (n : ℤ)
    rw [hPhi, if_pos (Int.natCast_nonneg n), hsgn0, one_mul, Int.toNat_natCast]
  exact (Finset.sum_congr rfl fun i _ => by rw [hentry i]).trans hsum

end HodgeAtoms
