module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.signed_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ramified_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public noncomputable section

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

/-- Construct the comparison on the full cone, then restrict its coefficients along the curve map. -/
theorem iritaniActualComparison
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    -- moving the bulk monomial `m` to the right of a class of degree `i`
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    -- Inversion and substitution take place over the full effective monoid `Wdeg`;
    -- the projection to the classes of `X` is the last step.
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ curve : DX → Wdeg, ∃ Ψ : Matrix K K R,
    (∃ A B C, ∃ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
      IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C ∧
      (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) ∧
      IsAdmissibleCoordinateInverse p eW Tθ Vθ ∧
      (∀ i j d m k z, coefW (Aθ i j) d m k z =
        if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
          bXt.repr ((A j d m k).coeff z.toNat) i else 0) ∧
      (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) ∧
      (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) ∧
      IsUnit Aθ ∧
      (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) ∧
      ∀ i j d m k z, coef (Ψ i j) d m k z = coefW (ΨW i j) (curve d) m k z) := by
  intro K IX IZ DX e p R uX uZ cn maps lat Wdeg eW stride coef S₀W RW coefW sgn hbXt curve
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hi := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbXt ampleW
  have hw := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbXt ampleW
  let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hdeg : ∀ a, (deg a : ZMod 2) = p a := by
    rintro (i | i)
    · exact Int.cast_natCast _
    · show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, add_zero]
  have hs : 0 < stride := by unfold stride; split <;> decide
  obtain ⟨Tθ, Vθ, hT, hV, hpar⟩ := exists_ramifiedSliceInverse p eW hen.1 hen.2 stride hs
    maps.1 hi.1 hi.2 (fun d => lat.1.2.2.2 d.val)
    (fun d => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g d.val)
    deg hdeg hw.1
  obtain ⟨A, B, C, hc⟩ := iritaniFiniteSliceComparisonColumns_exists X I r hr codimension g
    ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP
  obtain ⟨Aθ, Φθ, ha, hx, hz⟩ := IritaniFiniteSliceComparisonColumns.signedMatrices X I r hr
    codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C hc bXt hbXt
  have ha0 := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P A B C hc
  have hu : IsUnit Aθ := by
    refine (signedBlowup_isUnit (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r))))
      p eW hen.1 hen.2 bXt (Sum.elim (fun i => i.1) (fun i => i.1))
      (fun j k => A j 0 0 k) ?_ Aθ (fun i j k z => ha i j 0 0 k z)).1
    intro j k
    rw [hbXt]
    exact ha0 j k
  obtain ⟨σ, hσ⟩ := loopBulkSubstitution_ringHom p eW hen.1 hen.2 Vθ
    (fun i => ((isAdmissibleCoordinateInverse_iff p eW Tθ Vθ).mp hV i).1) hpar
  let ΨW := (Φθ * Ring.inverse Aθ).map σ
  have hf : ∀ c : ℝ, {d : DX | e d < c}.Finite :=
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2
  let Ψ : Matrix K K R := Matrix.of fun i j =>
    ⟨fun d => (ΨW i j).coeff (curve d), fun c => (hf c).subset fun _ h => h.2⟩
  exact ⟨Ψ, A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, hT, hV, ha, hx, hz, hu,
    fun i j => hσ _, fun _ _ _ _ _ _ => rfl⟩

end HodgeAtoms
