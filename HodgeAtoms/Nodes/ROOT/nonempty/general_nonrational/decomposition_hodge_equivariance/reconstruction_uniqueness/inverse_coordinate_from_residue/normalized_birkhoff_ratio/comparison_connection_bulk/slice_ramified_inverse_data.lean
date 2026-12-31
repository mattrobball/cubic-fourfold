module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.laurent
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.exponent_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.blowup_pair_injective
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.center_bound.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.ramified_inverse_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_pole_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.HahnSeries.Map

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti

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

/-- Inversion on the normalized slice preserves the grading and commutes with ramification. -/
@[blueprint "HodgeAtoms.slice_ramified_inverse_data"]
theorem slice_ramified_inverse_data
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ (Tθ Vθ V0 U0 : K → S₀W),
    (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    IsAdmissibleCoordinateInverse p eW maps.1 V0 →
    (∀ i, NovikovSuperSubstitution p eW V0 (target i) (U0 i)) →
      (∀ i, ((Vθ i).coeff 0).coeff 0 = 0) ∧
      (∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) ∧
    (∀ i d m k, (((Vθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((V0 i).coeff d).coeff m).coeff (k / stride) else 0) ∧
    (∀ (i : K) (d : ↥Wdeg) (n : K →₀ ℕ) (k : ℤ),
      (((U0 i).coeff d).coeff n).coeff k ≠ 0 →
      ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2 d.val
         - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - Sum.elim
           (fun i : Σ q, ιX q => (i.1 : ℤ))
           (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) α))
         = 2 - deg i)) := by
  intro K IX IZ p deg uX uZ Xt cn maps target Wdeg eW stride S₀W hXt
    Tθ Vθ V0 U0 hTθ hAdmθ hAdm0 hNsub
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have he_pos := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hstride_pos_nat : 0 < stride := by
    by_cases h : Even r <;> simp [stride, h]
  have hinit := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have h2Z : (2 : ZMod 2) = 0 := by decide
  have hnegZ : ∀ x : ZMod 2, -x = x := by decide
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hslice_mod2 : ∀ α : K, (sliceDeg α : ZMod 2) = p α := by
    intro α; cases α with
    | inl i => simp [sliceDeg, p]
    | inr i =>
      show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      simp [h2Z]
  let gr : Wdeg →+ ℤ := lat.1.2.2.2.comp Wdeg.subtype
  have heven (d : Wdeg) : Even (gr d) :=
    equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g d.val
  have hw (i : K) : ((2 - sliceDeg i : ℤ) : ZMod 2) = p i := by
    push_cast
    rw [h2Z, zero_sub, hnegZ, hslice_mod2]
  obtain ⟨V', _, huniq, _, _, hdegV, hsub⟩ :=
    novikovSuper_exists_homogeneous_inverse he_pos.1 he_pos.2 gr heven
      (fun i => 2 - sliceDeg i) hw hinit.1 hinit.2 hhom.1
  have heq := huniq V0 (fun i => ((isAdmissibleCoordinateInverse_iff ..).mp hAdm0 i).2.2)
  subst V'
  have parity (F : K → S₀W)
      (hF : ∀ i d (m : K →₀ ℕ) k, gr d - 2 * k + m.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠
        2 - sliceDeg i → (((F i).coeff d).coeff m).coeff k = 0)
      (i d m) (hne : ((F i).coeff d).coeff m ≠ 0) : (oddDegree p m : ZMod 2) = p i := by
    by_contra hbad
    apply hne
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_zero]
    apply hF
    intro he
    exact hbad ((oddDegree_eq_of_weight p sliceDeg hslice_mod2 m _ k (sliceDeg i)
      (heven d) he).trans (hslice_mod2 i))
  have hmaps1_par := parity maps.1 hhom.1
  have hV0_par := parity V0 hdegV
  have hVθ_stretch : ∀ i d m k, (((Vθ i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((V0 i).coeff d).coeff m).coeff (k / stride) else 0 :=
    admissibleInverse_ramify p eW he_pos.1 he_pos.2 stride hstride_pos_nat maps.1 V0 Tθ Vθ
      hinit.1 hinit.2 hmaps1_par hTθ hAdm0 hAdmθ
  have hVθ_zero : ∀ i, ((Vθ i).coeff 0).coeff 0 = 0 :=
    fun i => ((isAdmissibleCoordinateInverse_iff p eW Tθ Vθ).mp hAdmθ i).1
  have hVθ_par : ∀ i d m, ((Vθ i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i := by
    intro i d m hne
    have hexk : ∃ k : ℤ, (((Vθ i).coeff d).coeff m).coeff k ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (HahnSeries.ext (funext hall))
    obtain ⟨k, hk⟩ := hexk
    rw [hVθ_stretch i d m k] at hk
    by_cases hdiv : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdiv] at hk
      exact hV0_par i d m fun h0 => hk (by rw [h0, HahnSeries.coeff_zero])
    · exact absurd (ite_eq_right hdiv) hk
  refine ⟨hVθ_zero, hVθ_par, hVθ_stretch, ?_⟩
  intro i d n k hk
  by_contra hbad
  apply hk
  refine hsub (2 - deg i) (target i) (U0 i) ?_ (hNsub i) d n k hbad
  cases i with
  | inl i => exact hhom.2.1 i
  | inr i => exact hhom.2.2 i.2.1 ⟨i.1, i.2.2⟩

end HodgeAtoms
