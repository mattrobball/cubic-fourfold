module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_slice_restriction_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.bulk_derivative.zero_word
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.scalar_linear.energy
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.determined
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.graded_basis_component
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import Mathlib.Data.Finset.Fold
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_rw

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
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

@[blueprint "HodgeAtoms.comparison_column_transport_Phi_par"]
theorem comparison_column_transport_Phi_par
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let degNat : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ Wdeg
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let s : ℤ := sNat
    let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let chamberIndex (d : Wdeg) (k : ℤ) : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ
    let cX (i : IX) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    ∀ (B : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (C : Fin (r - 1) → K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ))
      (Φθ : Matrix K K RW),
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r)
      (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
    CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
    (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
        let p_in (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
          if δ = 0 ∧ m = 0 then
            Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
          else 0
        MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p_in R ∧
          (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
    (∀ j d m k, B j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.baseValue (sliceDeg j)
          (word (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))) (d.val, k) mJ) m) →
    (∀ l j d m k, C l j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.centerValue l (sliceDeg j)
          (word (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))) (d.val, k) mJ) m) →
    (∀ {F' : Type} [TopologicalSpace F'] (baseWt w' : ℤ)
      (f : (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
      (∀ mJ z q, ((f mJ).coeff z) q ≠ 0 → baseWt + mJ.sum (fun a e => (e : ℤ) * θ a) + 2 * (z : ℤ) + q = w') →
      ∀ (m : K →₀ ℕ) (z q : ℕ),
        ((finiteSliceRestrictionCoefficient p coordinates f m).coeff z) q ≠ 0 →
        baseWt + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) + 2 * (z : ℤ) + q = w') →
    (∀ (l : Λ) (d : Wdeg) (k : ℤ), la l = (d.val, k) ↔ s ∣ k ∧ l = chamberIndex d k) →
    ∀ i j d m, ((Φθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2 := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro F H K IX IZ p degNat sliceDeg uX uZ Xt cn Λ lat Wdeg eW RW coefW sgn J θ chamber laurent
    chamberDegree laurentDegree G coordinates sNat s sub la chamberIndex c cX cZ
    B C Φθ hΦinl hΦinr maps word hmaps hword hB_col hC_col hR_homog hla_eq_iff i j d m hne
  let wCol (j' : K) : G.1 (sliceDeg j') := word (sliceDeg j') ((Sum.elim cX cZ j') (sliceDeg j'))
  have hwt_even : ∀ l : Λ, Even (lat.1.2.2.2 l) := fun l =>
    equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g l
  have hsum_mod2 : ∀ m' : K →₀ ℕ,
      (m'.sum (fun i' e => (e : ℤ) * (2 - (sliceDeg i' : ℤ)))) % 2 = (TauCeti.oddDegree p m' : ℤ) % 2 :=
    fun m' => sum_mod2_sliceDeg m'
  have hslice_mod2 : ∀ j' : K, sliceDeg j' % 2 = degNat j' % 2 := fun j' => by
    cases j' <;> dsimp [sliceDeg, degNat] <;> omega
  have hex : ∃ k z : ℤ, coefW (Φθ i j) d m k z ≠ 0 := by
    by_contra h0; push Not at h0
    apply hne
    exact HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => h0 k z)
  obtain ⟨k, z, hkz⟩ := hex
  obtain ⟨Rj, hInj, hwj⟩ := hword (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))
  obtain ⟨_, _, _, vxj, _, uzj, _, _, _, _, _, _, _, _, hreB, hreZ⟩ :=
    completedFourierProjections_zero_word X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps (sliceDeg j) _ Rj hInj (wCol j) hwj
  cases i with
  | inl iX =>
    rw [hΦinl iX j d m k z] at hkz
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hkz
      have hrep : (bX iX.1).repr (((B j d m k).coeff z.toNat) iX.1) iX.2 ≠ 0 :=
        right_ne_zero_of_mul hkz
      have hcomp : ((B j d m k).coeff z.toNat) iX.1 ≠ 0 := fun h0 =>
        hrep (by rw [h0, map_zero, Finsupp.zero_apply])
      rw [hB_col j d m k] at hcomp
      have hsk : s ∣ k := by
        rw [finiteSliceRestrictionCoefficient_def, Polynomial.finsetSum_coeff, DirectSum.sum_apply] at hcomp
        obtain ⟨mJ, -, hmJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcomp
        rw [Polynomial.coeff_smul, DirectSum.smul_apply] at hmJ
        have hmv : maps.baseValue (sliceDeg j) (wCol j) (d.val, k) mJ ≠ 0 := fun h0 =>
          right_ne_zero_of_smul hmJ (by rw [h0, Polynomial.coeff_zero, DirectSum.zero_apply])
        by_contra hnot
        apply hmv
        exact fourierCoefficientReindex_eq_zero hreB (d.val, k) mJ fun l' hl' =>
          False.elim (hnot ((hla_eq_iff l' d k).mp hl').1)
      have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem (sliceDeg j) (wCol j))).2.2
      have hdeg := hR_homog (laurentDegree (d.val, k)) (sliceDeg j)
        (fun mJ => maps.baseValue (sliceDeg j) (wCol j) (d.val, k) mJ)
        (fun mJ z' q' hq' => hmem (d.val, k) mJ z' q' hq') m z.toNat iX.1 hcomp
      obtain ⟨tw, htw⟩ := hwt_even d.val
      have hsm := hsum_mod2 m
      have hsl_j := hslice_mod2 j
      have hk_even : Even (k * (if Even (r : ℤ) then -2 else -1)) := by
        by_cases hrE : Even (r : ℤ)
        · rw [if_pos hrE]; exact ⟨-k, by ring⟩
        · rw [if_neg hrE]
          have hsE : Even s := by
            dsimp only [s, sNat, ramificationIndex]; rw [if_neg hrE]
            refine ⟨(r : ℤ) - 1, ?_⟩
            have hnn : 0 ≤ 2 * ((r : ℤ) - 1) := by omega
            have := Int.toNat_of_nonneg hnn; omega
          obtain ⟨ts, hts⟩ := hsE
          obtain ⟨tk, htk⟩ := hsk
          exact ⟨-(ts * tk), by rw [htk, hts]; ring⟩
      obtain ⟨tk', htk'⟩ := hk_even
      dsimp only [laurentDegree] at hdeg
      change (TauCeti.oddDegree p m + iX.1) % 2 = degNat j % 2
      omega
    · rw [if_neg hz] at hkz; exact absurd rfl hkz
  | inr iZ =>
    rcases iZ with ⟨q, l, iZ⟩
    rw [hΦinr l ⟨q, iZ⟩ j d m k z] at hkz
    by_cases hz : 0 ≤ z
    · rw [if_pos hz] at hkz
      have hrep : (bZ q).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) q) iZ ≠ 0 := right_ne_zero_of_mul hkz
      have hcomp_pb : (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) q ≠ 0 := fun h0 =>
        hrep (by rw [h0, map_zero, Finsupp.zero_apply])
      have hcomp : ((C l j d m k).coeff z.toNat) q ≠ 0 := by
        intro h0; apply hcomp_pb
        exact (HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ
          (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) ((C l j d m k).coeff z.toNat) q).trans
          (by rw [h0, map_zero])
      rw [hC_col l j d m k] at hcomp
      have hk_form : ∃ l2 : ℤ, k = (s / ((r : ℤ) - 1)) * l2 + ((r : ℤ) * s) / (2 * ((r : ℤ) - 1)) := by
        rw [finiteSliceRestrictionCoefficient_def, Polynomial.finsetSum_coeff, DirectSum.sum_apply] at hcomp
        obtain ⟨mJ, -, hmJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcomp
        rw [Polynomial.coeff_smul, DirectSum.smul_apply] at hmJ
        have hmv : maps.centerValue l (sliceDeg j) (wCol j) (d.val, k) mJ ≠ 0 := fun h0 =>
          right_ne_zero_of_smul hmJ (by rw [h0, Polynomial.coeff_zero, DirectSum.zero_apply])
        by_contra hnot; push Not at hnot
        apply hmv
        exact fourierCoefficientReindex_eq_zero (hreZ l) (d.val, k) mJ fun p' hp' =>
          False.elim (hnot p'.2 (congrArg Prod.snd hp').symm)
      obtain ⟨l2, hl2⟩ := hk_form
      have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem l (sliceDeg j) (wCol j))).2.2
      have hdeg := hR_homog (laurentDegree (d.val, k)) ((sliceDeg j : ℤ) - r)
        (fun mJ => maps.centerValue l (sliceDeg j) (wCol j) (d.val, k) mJ)
        (fun mJ z' q' hq' => hmem (d.val, k) mJ z' q' hq') m z.toNat q hcomp
      obtain ⟨tw, htw⟩ := hwt_even d.val
      have hsm := hsum_mod2 m
      have hsl_j := hslice_mod2 j
      dsimp only [laurentDegree] at hdeg
      change (TauCeti.oddDegree p m + q) % 2 = degNat j % 2
      by_cases hrE : Even (r : ℤ)
      · rw [if_pos hrE] at hdeg
        obtain ⟨tr, htr⟩ := hrE
        omega
      · rw [if_neg hrE] at hdeg
        have hs_val : s = 2 * ((r : ℤ) - 1) := by
          dsimp only [s, sNat, ramificationIndex]; rw [if_neg hrE]
          exact Int.toNat_of_nonneg (by omega)
        have hr1_ne : (r : ℤ) - 1 ≠ 0 := by omega
        have hstride_val : s / ((r : ℤ) - 1) = 2 := by
          rw [hs_val, mul_comm, Int.mul_ediv_cancel_left 2 hr1_ne]
        have hamp_val : ((r : ℤ) * s) / (2 * ((r : ℤ) - 1)) = (r : ℤ) := by
          rw [hs_val, mul_comm (r : ℤ), Int.mul_ediv_cancel_left (r : ℤ) (by omega)]
        rw [hstride_val, hamp_val] at hl2
        omega
    · rw [if_neg hz] at hkz; exact absurd rfl hkz

@[blueprint "HodgeAtoms.comparison_column_transport_yprime"]
theorem comparison_column_transport_yprime
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let degNat : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let J := Fin N ×ₗ ℕ
    let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ Wdeg
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let laurentDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis
    let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let s : ℤ := sNat
    let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let chamberIndex (d : Wdeg) (k : ℤ) : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
    ∀ (A : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
      (B : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (C : Fin (r - 1) → K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ))
      (Aθ Φθ : Matrix K K RW),
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (degNat i) * bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 * (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j d m, ((Aθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2) →
    (∀ i j d m, ((Φθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2) →
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r)
      (wCol : ∀ j : K, G.1 (sliceDeg j)),
    (∀ j d m k, A j d m k =
      if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d k, 0) mJ) m else 0) →
    (∀ j d m k, B j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.baseValue (sliceDeg j) (wCol j) (d.val, k) mJ) m) →
    (∀ l j d m k, C l j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.centerValue l (sliceDeg j) (wCol j) (d.val, k) mJ) m) →
    (∀ i a, coordinates i a ≠ 0 → θ a = 2 - (sliceDeg i : ℤ)) →
    (∀ i a, coordinates i a ≠ 0 → (Odd (θ a) ↔ p i = 1)) →
    Function.Injective la →
    (∀ l1 l2, la (l1 + l2) = la l1 + la l2) →
    (∀ (d : Wdeg) (k : ℤ), s ∣ k → la (chamberIndex d k) = (d.val, k)) →
    (∀ (l : Λ) (d : Wdeg) (k : ℤ), la l = (d.val, k) ↔ s ∣ k ∧ l = chamberIndex d k) →
    (∀ (d : Wdeg) (k : ℤ), s ∣ k → wt (chamberIndex d k) = wt d.val + k * (if Even (r : ℤ) then -2 else -1)) →
    (∀ d : Wdeg, d.val.2 2 = 0) →
    ∀ (w : ℤ) (y' : G.1 w) (aVec_y' φVec_y' : K → RW),
    (∀ i d m k z, coefW (aVec_y' i) d m k z =
      if 0 ≤ z ∧ s ∣ k then sgn m (degNat i) *
        bXt.repr ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w y' (chamberIndex d k, 0) mJ) m).coeff z.toNat) i
      else 0) →
    (∀ (i : IX) d m k z, coefW (φVec_y' (.inl i)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.baseValue w y' (d.val, k) mJ) m).coeff z.toNat) i.1) i.2
      else 0) →
    (∀ (l : Fin (r - 1)) (i : IZ) d m k z, coefW (φVec_y' (.inr ⟨i.1, l, i.2⟩)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w y' (d.val, k) mJ) m).coeff z.toNat)) i.1) i.2
      else 0) →
    ∀ (eK : Fin (Fintype.card K) ≃ K)
      (vf : ∀ a : Fin (Fintype.card K), G.1 (sliceDeg (eK a)))
      (hvf_eq : ∀ a, (vf a).val = (wCol (eK a)).val)
      (c_f : Fin (Fintype.card K) → Λ → (J →₀ ℕ) → Polynomial ℂ)
      (hc_wt : ∀ a, (∀ l mJ, l ∉ Ct ∨ (∃ j, Odd (θ j) ∧ 1 < mJ j) → c_f a l mJ = 0) ∧
        ∀ l mJ z', (c_f a l mJ).coeff z' ≠ 0 →
          wt l + mJ.sum (fun b e => (e : ℤ) * θ b) + 2 * (z' : ℤ) = w - (sliceDeg (eK a) : ℤ))
      (cT_f cLa_f : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
      (hcRe : ∀ a, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c_f a) (cT_f a) ∧
        FourierCoefficientReindex la (c_f a) (cLa_f a))
      (valT : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
      (hActT : ∀ a, FourierChamberScalarAction θ (cT_f a)
        (maps.blowup (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valT a))
      (hsumT : (maps.blowup w (TauCeti.ModuleTower.toLimQuotients _ _ y')).val = ∑ a, valT a)
      (valB : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (hActB : ∀ a, FourierChamberScalarAction θ (cLa_f a)
        (maps.base (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valB a))
      (hsumB : (maps.base w (TauCeti.ModuleTower.toLimQuotients _ _ y')).val = ∑ a, valB a)
      (hvalZ : ∀ l : Fin (r - 1), ∃ valZ : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ),
        (∀ a, FourierChamberScalarAction θ (cLa_f a)
          (maps.center l (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valZ a)) ∧
        (maps.center l w (TauCeti.ModuleTower.toLimQuotients _ _ y')).val = ∑ a, valZ a),
    φVec_y' = (Φθ * Ring.inverse Aθ).mulVec aVec_y' := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  intro F H K IX IZ p degNat sliceDeg uX uZ Xt cn Λ lat Wdeg Ct wt eW RW coefW sgn J θ chamber
    laurent chamberDegree laurentDegree G coordinates sNat s sub la chamberIndex
    A B C Aθ Φθ hAθ hΦinl hΦinr hIsUnit hAθ_par hΦθ_par maps wCol hA_col hB_col hC_col
    hcoord_wt hcoord_par hla_inj hla_add hla_chamberIndex hla_eq_iff hwt_chamber hd_last_zero
    w y' aVec_y' φVec_y' haVec_y' hφVec_inl_y' hφVec_inr_y' eK vf hvf_eq
    c_f hc_wt cT_f cLa_f hcRe valT hActT hsumT valB hActB hsumB hvalZ
  obtain ⟨heW_pos, heW_fin⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  let loBound (w' : ℤ) (d : Wdeg) (m : K →₀ ℕ) : ℤ :=
    min 0 (wt d.val + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) - w')
  have hR_not_sq : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f : (J →₀ ℕ) → M) (m : K →₀ ℕ),
      ¬ OddSquarefree p m → finiteSliceRestrictionCoefficient p coordinates f m = 0 := by
    intro M _ _ f m hm
    rw [finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_eq_zero fun mJ _ => ?_
    rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, zero_smul]
  have hlo_cLa : ∀ (a : Fin (Fintype.card K)) (d : Wdeg) (m : K →₀ ℕ),
      ∃ lo : ℤ, ∀ k < lo, finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => cLa_f a (d.val, k) mJ) m = 0 := by
    intro a d m
    refine ⟨loBound (w - (sliceDeg (eK a) : ℤ)) d m, fun k hk => ?_⟩
    rw [finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_eq_zero fun mJ _ => ?_
    by_contra hne
    have hw_ne := left_ne_zero_of_smul hne
    have hc_ne := right_ne_zero_of_smul hne
    have hsk_c : s ∣ k ∧ cLa_f a (d.val, k) mJ = c_f a (chamberIndex d k) mJ := by
      by_cases hsk : s ∣ k
      · refine ⟨hsk, ?_⟩
        rw [← hla_chamberIndex d k hsk]
        exact fourierCoefficientReindex_apply_of_injective (hcRe a).2 hla_inj _ _
      · exfalso
        exact hc_ne (fourierCoefficientReindex_eq_zero (hcRe a).2 (d.val, k) mJ fun l' hl' =>
          False.elim (hsk ((hla_eq_iff l' d k).mp hl').1))
    rw [hsk_c.2] at hc_ne
    obtain ⟨z', hz'⟩ : ∃ z', (c_f a (chamberIndex d k) mJ).coeff z' ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (Polynomial.ext fun z' => by rw [h0 z', Polynomial.coeff_zero])
    have hwt_c := (hc_wt a).2 (chamberIndex d k) mJ z' hz'
    have hsum_eq : mJ.sum (fun b e => (e : ℤ) * θ b) =
        m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) := by
      let Lc (b : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
        ∑ i, coordinates i b • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
      have hx : ∀ b (n' : K →₀ ℕ), (Lc b).coeff n' ≠ 0 →
          n'.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) = θ b := by
        intro b n' hn'
        dsimp only [Lc] at hn'
        rw [superCoeff_sum] at hn'
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
        rw [SuperMvPowerSeries.coeff_smul] at hi
        have hci : coordinates i b ≠ 0 := left_ne_zero_of_smul hi
        have hn1 : n' = Finsupp.single i 1 := by
          by_contra hne'
          exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
        rw [hn1, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
        exact (hcoord_wt i b hci).symm
      have h1 := superLinearForms_prod_weight (par := p) (wJ := θ)
        (wK := fun i => 2 - (sliceDeg i : ℤ)) (x := Lc) hx mJ mJ.support.sort m hw_ne
      have hL : (mJ.support.sort.map fun b => (mJ b : ℤ) * θ b).sum =
          mJ.sum (fun b e => (e : ℤ) * θ b) := by
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]; rfl
      rw [hL] at h1; exact h1.symm
    rw [hwt_chamber d k hsk_c.1, hsum_eq] at hwt_c
    dsimp only [loBound] at hk
    split_ifs at hwt_c <;> omega
  let c_RW (j : K) : RW :=
    rwOfPolyFamily p eW heW_fin
      (fun d m k => sgn m (degNat j) •
        finiteSliceRestrictionCoefficient p coordinates (fun mJ => cLa_f (eK.symm j) (d.val, k) mJ) m)
      (fun d m k hm => by rw [hR_not_sq _ m hm, smul_zero])
      (fun d m => let ⟨lo, hlo⟩ := hlo_cLa (eK.symm j) d m; ⟨lo, fun k hk => by rw [hlo k hk, smul_zero]⟩)
  have hc_RW_coeff : ∀ j d m k z, coefW (c_RW j) d m k z =
      if 0 ≤ z then sgn m (degNat j) *
        (finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => cLa_f (eK.symm j) (d.val, k) mJ) m).coeff z.toNat
      else 0 := by
    intro j d m k z
    dsimp only [coefW, c_RW]
    rw [rwOfPolyFamily_coeff]
    by_cases hz : 0 ≤ z <;> simp [hz]
  have hsub1_Ct : ∀ l ∈ Ct, sub.1 l ∈ Wdeg := by
    intro l hl
    have hl' : l ∈ Wdeg ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])} := hl
    rw [AddSubmonoid.mem_sup] at hl'
    obtain ⟨y1, hy1, z2, hz2, rfl⟩ := hl'
    rw [AddSubmonoid.mem_sup] at hy1
    obtain ⟨d0, hd0, z1, hz1, rfl⟩ := hy1
    rw [AddSubmonoid.mem_closure_singleton] at hz1 hz2
    obtain ⟨j1, rfl⟩ := hz1
    obtain ⟨i1, rfl⟩ := hz2
    have hsubQ : sub.1 d0 = d0 := by
      have hm := hd_last_zero ⟨d0, hd0⟩
      refine Prod.ext rfl ?_
      funext idx; fin_cases idx
      · rfl
      · change d0.2 1 + d0.2 2 = d0.2 1; rw [hm, add_zero]
      · exact hm.symm
    have hsubS : sub.1 (0, ![0, 0, 1]) = (0, ![0, 1, 0]) := rfl
    have hsubQv : sub.1 (0, ![0, 1, -1]) = 0 :=
      Prod.ext rfl (by funext idx; fin_cases idx <;> rfl)
    have hyQW : (0, ![0, 1, 0]) ∈ Wdeg :=
      blowupExceptionalFiberLine_mem_qW ℂ X.over I r hr codimension _ g
    rw [map_add, map_add, map_nsmul, map_nsmul, hsubQ, hsubQv, hsubS, smul_zero, add_zero]
    exact Wdeg.add_mem hd0 (Wdeg.nsmul_mem hyQW i1)
  have hcLa_W : ∀ (j : K) (l : Λ × ℤ) (mJ : J →₀ ℕ), l.1 ∉ Wdeg → cLa_f (eK.symm j) l mJ = 0 := by
    intro j l mJ hl
    refine fourierCoefficientReindex_eq_zero (hcRe (eK.symm j)).2 l mJ fun l' hll => ?_
    by_cases hCt : l' ∈ Ct
    · exact absurd (congrArg Prod.fst hll ▸ hsub1_Ct l' hCt) hl
    · exact (hc_wt (eK.symm j)).1 l' mJ (Or.inl hCt)
  have hlo_cLa_pt : ∀ (j : K) (d : Wdeg) (mJ : J →₀ ℕ),
      ∃ lo : ℤ, ∀ k < lo, cLa_f (eK.symm j) (d.val, k) mJ = 0 := by
    intro j d mJ
    refine ⟨min 0 (wt d.val + mJ.sum (fun b e => (e : ℤ) * θ b) - (w - (sliceDeg (eK (eK.symm j)) : ℤ))),
      fun k hk => ?_⟩
    by_cases hsk : s ∣ k
    · rw [← hla_chamberIndex d k hsk,
        fourierCoefficientReindex_apply_of_injective (hcRe (eK.symm j)).2 hla_inj]
      ext z'
      by_contra hne
      have hwt_c := (hc_wt (eK.symm j)).2 (chamberIndex d k) mJ z' hne
      rw [hwt_chamber d k hsk] at hwt_c
      split_ifs at hwt_c <;> omega
    · exact fourierCoefficientReindex_eq_zero (hcRe (eK.symm j)).2 (d.val, k) mJ fun l' hl' =>
        False.elim (hsk ((hla_eq_iff l' d k).mp hl').1)
  have ha_mul : aVec_y' = Aθ.mulVec c_RW := by
    let vT_Λ (j : K) (l : Λ) (mJ : J →₀ ℕ) :=
      maps.blowupValue (sliceDeg j) (wCol j) (l, 0) mJ
    let valT_Λ (j : K) (l : Λ) (mJ : J →₀ ℕ) :=
      valT (eK.symm j) (l, 0) mJ
    let outT_Λ (l : Λ) (mJ : J →₀ ℕ) :=
      maps.blowupValue w y' (l, 0) mJ
    let vT_La (j : K) (lk : Λ × ℤ) (mJ : J →₀ ℕ) :=
      if h' : ∃ l : Λ, la l = lk then vT_Λ j (Classical.choose h') mJ else 0
    let valT_La (j : K) (lk : Λ × ℤ) (mJ : J →₀ ℕ) :=
      if h' : ∃ l : Λ, la l = lk then valT_Λ j (Classical.choose h') mJ else 0
    let outT_La (lk : Λ × ℤ) (mJ : J →₀ ℕ) :=
      if h' : ∃ l : Λ, la l = lk then outT_Λ (Classical.choose h') mJ else 0
    have hre_of_if : ∀ {M' : Type} [AddCommMonoid M'] (g' : Λ → (J →₀ ℕ) → M'),
        FourierCoefficientReindex la g'
          (fun lk mJ => if h' : ∃ l : Λ, la l = lk then g' (Classical.choose h') mJ else 0) := by
      intro M' _ g'
      obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite (exponent := la) (v := g')
        fun lk mJ => by
          by_cases h' : ∃ l : Λ, la l = lk
          · refine (Set.finite_singleton (Classical.choose h')).subset fun l hl => ?_
            exact Set.mem_singleton_iff.mpr (hla_inj (hl.1.trans (Classical.choose_spec h').symm))
          · refine Set.finite_empty.subset fun l hl => h' ⟨l, hl.1⟩
      have heq_out : out = fun lk mJ => if h' : ∃ l : Λ, la l = lk then g' (Classical.choose h') mJ else 0 := by
        funext lk mJ
        by_cases h' : ∃ l : Λ, la l = lk
        · rw [dif_pos h']
          have h1 := fourierCoefficientReindex_apply_of_injective hout hla_inj (Classical.choose h') mJ
          rwa [Classical.choose_spec h'] at h1
        · rw [dif_neg h']
          exact fourierCoefficientReindex_eq_zero hout lk mJ fun l hl => False.elim (h' ⟨l, hl⟩)
      rwa [heq_out] at hout
    have hActT_Λ : ∀ j : K, FourierChamberScalarAction θ (c_f (eK.symm j)) (vT_Λ j) (valT_Λ j) := by
      intro j
      have ha := hActT (eK.symm j)
      have hv_eq : (maps.blowup (sliceDeg (eK (eK.symm j)))
          (TauCeti.ModuleTower.toLimQuotients _ _ (vf (eK.symm j)))).val =
          maps.blowupValue (sliceDeg j) (wCol j) := by
        rw [FourierProjectionMaps.blowup_eq_blowupValue]
        exact maps.blowupValue_congr (by simp) (vf (eK.symm j)) (wCol j)
          ((hvf_eq (eK.symm j)).trans (by rw [eK.apply_symm_apply]))
      rw [hv_eq] at ha
      exact blowup_chamberAction_restrict_zero θ (c_f (eK.symm j)) (cT_f (eK.symm j))
        (maps.blowupValue (sliceDeg j) (wCol j)) (valT (eK.symm j)) (hcRe (eK.symm j)).1
        (fun lk mJ hne0 => (mem_fourierTargetPositivePiece_iff.mp
          (maps.blowupValue_mem (sliceDeg j) (wCol j))).1 lk mJ (Or.inl fun hmem => hne0 hmem.2))
        ha
    have hActT_La : ∀ j : K, FourierChamberScalarAction θ (cLa_f (eK.symm j)) (vT_La j) (valT_La j) :=
      fun j => fourierChamberScalarAction_reindex θ la la la hla_inj hla_inj hla_inj
        (fun a b => (hla_add a b).symm)
        (c_f (eK.symm j)) (cLa_f (eK.symm j)) (vT_Λ j) (valT_Λ j) (vT_La j) (valT_La j)
        (hActT_Λ j) (hcRe (eK.symm j)).2 (hre_of_if (vT_Λ j)) (hre_of_if (valT_Λ j))
    have houtT_La : outT_La = ∑ j : K, valT_La j := by
      funext lk mJ
      rw [Finset.sum_apply, Finset.sum_apply]
      dsimp only [outT_La, valT_La]
      by_cases h' : ∃ l : Λ, la l = lk
      · rw [dif_pos h']
        simp_rw [dif_pos h']
        dsimp only [outT_Λ, valT_Λ]
        have h1 := congrFun (congrFun hsumT (Classical.choose h', 0)) mJ
        rw [FourierProjectionMaps.blowup_eq_blowupValue] at h1
        rw [h1, Finset.sum_apply, Finset.sum_apply]
        exact (Equiv.sum_comp eK.symm (fun a => valT a (Classical.choose h', 0) mJ)).symm
      · rw [dif_neg h']
        simp_rw [dif_neg h']
        simp
    have hvT_W : ∀ (j : K) (lk : Λ × ℤ) (mJ : J →₀ ℕ), lk.1 ∉ Wdeg → vT_La j lk mJ = 0 := by
      intro j lk mJ hlk
      dsimp only [vT_La]
      split_ifs with h'
      · have hch := Classical.choose_spec h'
        by_cases hCt : Classical.choose h' ∈ Ct
        · exact absurd (congrArg Prod.fst hch ▸ hsub1_Ct _ hCt) hlk
        · exact (mem_fourierTargetPositivePiece_iff.mp
            (maps.blowupValue_mem (sliceDeg j) (wCol j))).1 (Classical.choose h', 0) mJ
            (Or.inl fun hmem => hCt hmem.1)
      · rfl
    have hlo_vT : ∀ (j : K) (d : Wdeg) (mJ : J →₀ ℕ),
        ∃ lo : ℤ, ∀ k < lo, vT_La j (d.val, k) mJ = 0 := by
      intro j d mJ
      refine ⟨min 0 (wt d.val + mJ.sum (fun b e => (e : ℤ) * θ b) - (sliceDeg j : ℤ)),
        fun k hk => ?_⟩
      dsimp only [vT_La]
      split_ifs with h'
      · have hch := Classical.choose_spec h'
        obtain ⟨hsk, hl_eq⟩ := (hla_eq_iff _ d k).mp hch
        rw [hl_eq]
        ext z' q'
        by_contra hne
        have hmem := (mem_fourierTargetPositivePiece_iff.mp
          (maps.blowupValue_mem (sliceDeg j) (wCol j))).2.2 (chamberIndex d k, 0) mJ z' q' hne
        dsimp only [chamberDegree] at hmem
        rw [hwt_chamber d k hsk] at hmem
        split_ifs at hmem <;> omega
      · rfl
    have hvT_eval : ∀ (j : K) (d : Wdeg) (k : ℤ) (mJ : J →₀ ℕ),
        vT_La j (d.val, k) mJ = if s ∣ k then maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d k, 0) mJ else 0 := by
      intro j d k mJ
      dsimp only [vT_La, vT_Λ]
      by_cases hsk : s ∣ k
      · have hex : ∃ l : Λ, la l = (d.val, k) := ⟨chamberIndex d k, hla_chamberIndex d k hsk⟩
        rw [dif_pos hex, if_pos hsk]
        have hch : Classical.choose hex = chamberIndex d k :=
          ((hla_eq_iff _ d k).mp (Classical.choose_spec hex)).2
        rw [hch]
      · have hnex : ¬ ∃ l : Λ, la l = (d.val, k) := fun ⟨l, hl⟩ => hsk ((hla_eq_iff l d k).mp hl).1
        rw [dif_neg hnex, if_neg hsk]
    have houtT_eval : ∀ (d : Wdeg) (k : ℤ) (mJ : J →₀ ℕ),
        outT_La (d.val, k) mJ = if s ∣ k then maps.blowupValue w y' (chamberIndex d k, 0) mJ else 0 := by
      intro d k mJ
      dsimp only [outT_La, outT_Λ]
      by_cases hsk : s ∣ k
      · have hex : ∃ l : Λ, la l = (d.val, k) := ⟨chamberIndex d k, hla_chamberIndex d k hsk⟩
        rw [dif_pos hex, if_pos hsk]
        have hch : Classical.choose hex = chamberIndex d k :=
          ((hla_eq_iff _ d k).mp (Classical.choose_spec hex)).2
        rw [hch]
      · have hnex : ¬ ∃ l : Λ, la l = (d.val, k) := fun ⟨l, hl⟩ => hsk ((hla_eq_iff l d k).mp hl).1
        rw [dif_neg hnex, if_neg hsk]
    refine rw_mulVec_of_chamberAction_parity p degNat eW heW_pos heW_fin Aθ c_RW aVec_y' hAθ_par ?_
    intro i d m hm
    refine chamberAction_to_rw_conv Wdeg p degNat eW heW_pos heW_fin θ coordinates hcoord_par
      (fun j => cLa_f (eK.symm j)) vT_La outT_La valT_La
      hActT_La houtT_La hcLa_W hvT_W hlo_cLa_pt hlo_vT
      (bXt.coord i) c_RW (fun j => Aθ i j) (aVec_y' i) (degNat i)
      (fun j d' m' k' z' => by
        change coefW (Aθ i j) d' m' k' z' = _
        rw [hAθ i j d' m' k' z', hA_col j d' m' k']
        have hfn : (fun mJ => vT_La j (d'.val, k') mJ) =
            fun mJ => if s ∣ k' then maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d' k', 0) mJ else 0 :=
          funext (hvT_eval j d' k')
        rw [hfn]
        by_cases hz' : 0 ≤ z' <;> by_cases hsk' : s ∣ k'
        · simp only [hz', hsk', ite_true, sgn, degNat, Module.Basis.coord_apply]; rfl
        · simp [hz', hsk', finiteSliceRestrictionCoefficient_def]
        · simp [hz']
        · simp [hz'])
      hc_RW_coeff
      (fun d' m' k' z' => by
        change coefW (aVec_y' i) d' m' k' z' = _
        rw [haVec_y' i d' m' k' z']
        have hfn : (fun mJ => outT_La (d'.val, k') mJ) =
            fun mJ => if s ∣ k' then maps.blowupValue w y' (chamberIndex d' k', 0) mJ else 0 :=
          funext (houtT_eval d' k')
        rw [hfn]
        by_cases hz' : 0 ≤ z' <;> by_cases hsk' : s ∣ k'
        · simp only [hz', hsk', and_self, ite_true, sgn, Module.Basis.coord_apply]; rfl
        · simp [hz', hsk', finiteSliceRestrictionCoefficient_def]
        · simp [hz']
        · simp [hz'])
      d m hm
  have hφ_mul : φVec_y' = Φθ.mulVec c_RW := by
    refine rw_mulVec_of_chamberAction_parity p degNat eW heW_pos heW_fin Φθ c_RW φVec_y' hΦθ_par ?_
    intro i d m hm
    cases i with
    | inl iX =>
      have hActB' : ∀ j : K, FourierChamberScalarAction θ (cLa_f (eK.symm j))
          (maps.baseValue (sliceDeg j) (wCol j)) (valB (eK.symm j)) := by
        intro j
        have hb := hActB (eK.symm j)
        have hv_eq : (maps.base (sliceDeg (eK (eK.symm j)))
            (TauCeti.ModuleTower.toLimQuotients _ _ (vf (eK.symm j)))).val =
            maps.baseValue (sliceDeg j) (wCol j) := by
          rw [FourierProjectionMaps.base_eq_baseValue]
          exact maps.baseValue_congr (by simp) (vf (eK.symm j)) (wCol j)
            ((hvf_eq (eK.symm j)).trans (by rw [eK.apply_symm_apply]))
        rwa [hv_eq] at hb
      have houtB' : maps.baseValue w y' = ∑ j : K, valB (eK.symm j) := by
        rw [← FourierProjectionMaps.base_eq_baseValue, hsumB]
        exact (Equiv.sum_comp eK.symm valB).symm
      refine chamberAction_to_rw_conv Wdeg p degNat eW heW_pos heW_fin θ coordinates hcoord_par
        (fun j => cLa_f (eK.symm j))
        (fun j => maps.baseValue (sliceDeg j) (wCol j)) (maps.baseValue w y')
        (fun j => valB (eK.symm j)) hActB' houtB' hcLa_W
        (fun j lk mJ hlk => (mem_fourierTargetPositivePiece_iff.mp
          (maps.baseValue_mem (sliceDeg j) (wCol j))).1 lk mJ (Or.inl hlk))
        hlo_cLa_pt
        (fun j d' mJ => (mem_fourierTargetPositivePiece_iff.mp
          (maps.baseValue_mem (sliceDeg j) (wCol j))).2.1 d'.val mJ)
        (((bX iX.1).coord iX.2).comp (DirectSum.component ℂ ℕ
          (fun q => (Hℂ (TopCat.of (ComplexPoint X.over)) q : Type)) iX.1))
        c_RW (fun j => Φθ (.inl iX) j) (φVec_y' (.inl iX)) iX.1
        (fun j d' m' k' z' => by
          change coefW (Φθ (.inl iX) j) d' m' k' z' = _
          rw [hΦinl iX j d' m' k' z', hB_col j d' m' k']
          by_cases hz' : 0 ≤ z'
          · simp only [hz', ite_true, sgn, LinearMap.comp_apply, Module.Basis.coord_apply]; rfl
          · simp [hz'])
        hc_RW_coeff
        (fun d' m' k' z' => by
          change coefW (φVec_y' (.inl iX)) d' m' k' z' = _
          rw [hφVec_inl_y' iX d' m' k' z']
          by_cases hz' : 0 ≤ z'
          · simp only [hz', ite_true, sgn, LinearMap.comp_apply, Module.Basis.coord_apply]; rfl
          · simp [hz'])
        d m hm
    | inr iZ =>
      rcases iZ with ⟨q, l, iZ⟩
      obtain ⟨valZ, hActZ, hsumZ⟩ := hvalZ l
      have hActZ' : ∀ j : K, FourierChamberScalarAction θ (cLa_f (eK.symm j))
          (maps.centerValue l (sliceDeg j) (wCol j)) (valZ (eK.symm j)) := by
        intro j
        have hz := hActZ (eK.symm j)
        have hv_eq : (maps.center l (sliceDeg (eK (eK.symm j)))
            (TauCeti.ModuleTower.toLimQuotients _ _ (vf (eK.symm j)))).val =
            maps.centerValue l (sliceDeg j) (wCol j) := by
          rw [FourierProjectionMaps.center_eq_centerValue]
          exact maps.centerValue_congr l (by simp) (vf (eK.symm j)) (wCol j)
            ((hvf_eq (eK.symm j)).trans (by rw [eK.apply_symm_apply]))
        rwa [hv_eq] at hz
      have houtZ' : maps.centerValue l w y' = ∑ j : K, valZ (eK.symm j) := by
        rw [← FourierProjectionMaps.center_eq_centerValue, hsumZ]
        exact (Equiv.sum_comp eK.symm valZ).symm
      refine chamberAction_to_rw_conv Wdeg p degNat eW heW_pos heW_fin θ coordinates hcoord_par
        (fun j => cLa_f (eK.symm j))
        (fun j => maps.centerValue l (sliceDeg j) (wCol j)) (maps.centerValue l w y')
        (fun j => valZ (eK.symm j)) hActZ' houtZ' hcLa_W
        (fun j lk mJ hlk => (mem_fourierTargetPositivePiece_iff.mp
          (maps.centerValue_mem l (sliceDeg j) (wCol j))).1 lk mJ (Or.inl hlk))
        hlo_cLa_pt
        (fun j d' mJ => (mem_fourierTargetPositivePiece_iff.mp
          (maps.centerValue_mem l (sliceDeg j) (wCol j))).2.1 d'.val mJ)
        ((((bZ q).coord iZ).comp (DirectSum.component ℂ ℕ
          (fun q' => (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q' : Type)) q)).comp
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)).toLinearMap)
        c_RW (fun j => Φθ (.inr ⟨q, l, iZ⟩) j) (φVec_y' (.inr ⟨q, l, iZ⟩)) q
        (fun j d' m' k' z' => by
          change coefW (Φθ (.inr ⟨q, l, iZ⟩) j) d' m' k' z' = _
          rw [hΦinr l ⟨q, iZ⟩ j d' m' k' z', hC_col l j d' m' k']
          by_cases hz' : 0 ≤ z'
          · simp only [hz', ite_true, sgn, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Module.Basis.coord_apply]; rfl
          · simp [hz'])
        hc_RW_coeff
        (fun d' m' k' z' => by
          change coefW (φVec_y' (.inr ⟨q, l, iZ⟩)) d' m' k' z' = _
          rw [hφVec_inr_y' l ⟨q, iZ⟩ d' m' k' z']
          by_cases hz' : 0 ≤ z'
          · simp only [hz', ite_true, sgn, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Module.Basis.coord_apply]; rfl
          · simp [hz'])
        d m hm
  have hcancel : (Φθ * Ring.inverse Aθ) * Aθ = Φθ := by
    exact (mul_assoc Φθ (Ring.inverse Aθ) Aθ).trans
      ((congrArg (fun T : Matrix K K RW => Φθ * T)
        (Ring.inverse_mul_cancel Aθ hIsUnit)).trans (mul_one Φθ))
  rw [hφ_mul, ha_mul, Matrix.mulVec_mulVec c_RW (Φθ * Ring.inverse Aθ) Aθ]
  exact congrArg (fun M : Matrix K K RW => M.mulVec c_RW) hcancel.symm

end HodgeAtoms
