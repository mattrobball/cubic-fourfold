module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_aux_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_curve_support_unit_column
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_vfields
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_leading_z
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude.api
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

/-- The first two auxiliary coordinates vanish on the centre block at nonnegative loop powers and on the corresponding coordinates of the point. -/
theorem comparisonAuxSupport_Z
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
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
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
    -- the coordinates of the points of the base and of the center branches
    ∀ V U UW : K → S₀W, IsAdmissibleCoordinateInverse p eW maps.1 V →
    (∀ i, NovikovSuperSubstitution p eW V (target i) (U i)) →
    (∀ i d m k, (((UW i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((U i).coeff d).coeff m).coeff (k / stride) else 0) →
    ∀ a : Fin 3, a ≠ 2 →
    (∀ (i : Σ q, Fin (r - 1) × ιZ q) j d m k (n : ℕ), coefW (ΨW (.inr i) j) d m k (n : ℤ) ≠ 0 → d.val.2 a = 0) ∧
    ∀ (i : Σ q, Fin (r - 1) × ιZ q) d m k, (((UW (.inr i)).coeff d).coeff m).coeff k ≠ 0 → d.val.2 a = 0 := by
  intro K IX IZ p uX uZ Xt cn maps target Wdeg eW stride S₀W RW coefW sgn hbasis
  intro A B C Aθ Φθ ΨW Tθ Vθ hc hT hV ha hx hz hu hsub V U UW hadm hn hUW a ha₂
  let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
  let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    (DirectSum.of _ i.1 (bZ i.1 i.2))
  obtain ⟨b₁, hb₁⟩ := directSum_basis_of ιX (fun q => ↥(Hℂ (TopCat.of (ComplexPoint X.over)) q)) bX
  obtain ⟨b₂, hb₂⟩ := directSum_basis_of ιZ (fun q => ↥(Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)) bZ
  have hφX (i : IX) : b₁ i = φX i := hb₁ i
  have hφZ (i : IZ) : b₂ i = φZ i :=
    (hb₂ i).trans (masterCenterNormalData_pullback_apply X I r hr codimension _).symm
  obtain ⟨vX, vZ, hvX, hvZ⟩ := exists_vXZ X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt b₁ b₂ hφX hφZ ΨW
  have hO := comparisonCurveSupport_origin_eq X I r hr codimension g ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne bXt hbasis A B C Aθ Φθ ΨW Tθ Vθ hc hV ha hu hsub
  let i₀ := hUnitX.choose
  have hlead := comparisonCurveSupport_leadingZ X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hbasis A B C Aθ Φθ ΨW Tθ Vθ hc hT hV ha hx hz hu hsub
    V U UW hadm hn hUW vX vZ hvX hvZ hO i₀ hUnitX.choose_spec
  have hdata := comparisonAux_data X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hbasis A B C Aθ Φθ ΨW Tθ Vθ hc hT hV ha hx hz hu hsub
    V U UW hadm hn hUW vX vZ hvX hvZ a ha₂
  have hind : LinearIndependent ℂ φZ := by
    rw [show φZ = ⇑b₂ from (funext hφZ).symm]
    exact b₂.linearIndependent
  have hsgn (m : K →₀ ℕ) (q : ℕ) : sgn m q ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hscalar (t : Fin (r - 1)) : (qAmplitude r : ℂ) * qPhase r t.val ≠ 0 := by
    rw [qAmplitude_def, qPhase_def]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    have hr' : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r from hr)
    exact_mod_cast inv_ne_zero (Real.sqrt_pos_of_pos (sub_pos.mpr hr')).ne'
  have hvan (t : Fin (r - 1)) := hdata.2 t (.inl ⟨0, i₀⟩) (centerAmplitudePower r hr)
    _ (hscalar t) (hlead t)
  constructor
  · rintro ⟨q, t, i⟩ j d m k n hne
    by_contra haux
    have hv := (hvan t (d.val, k) m haux).2 j
    have hs := (hvZ t j (d.val, k) m n).symm.trans (by rw [hv, Polynomial.coeff_zero])
    have he := (Fintype.linearIndependent_iff.mp hind) _ hs ⟨q, i⟩
    dsimp only at he
    rw [dite_eq_left d.property] at he
    exact hne ((mul_eq_zero.mp he).resolve_left (hsgn m q))
  · rintro ⟨q, t, i⟩ d m k hne
    by_contra haux
    have hs := (hvan t (d.val, k) m haux).1
    have h₁ : ((d.val, k) : L) ≠ (0, -(stride : ℤ)) := by
      intro he
      exact haux (congrArg (fun l : L => l.1.2 a) he)
    have h₂ : ((d.val, k) : L) ≠ 0 := by
      intro he
      exact haux (congrArg (fun l : L => l.1.2 a) he)
    dsimp only at hs
    dsimp only [stride] at h₁
    simp only [h₁, h₂, false_and, ite_false, add_zero, sub_zero] at hs
    have he := (Fintype.linearIndependent_iff.mp hind) _ hs ⟨q, i⟩
    dsimp only at he
    rw [dite_eq_left d.property] at he
    exact hne he


end HodgeAtoms
