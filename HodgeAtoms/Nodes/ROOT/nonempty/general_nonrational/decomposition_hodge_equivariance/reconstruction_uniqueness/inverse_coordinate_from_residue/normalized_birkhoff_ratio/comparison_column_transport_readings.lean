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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_yprime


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

theorem comparison_column_transport_readings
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
    let s : ℤ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let degNat : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let wt := lat.1.2.2.2
    let Ct := lat.2.1.2.2
    let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
    let incl (l : Λ) : Λ × ℤ := (l, 0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let chamberIndex (d : Wdeg) (k : ℤ) : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
    let loBound (w' : ℤ) (d : Wdeg) (m : K →₀ ℕ) : ℤ :=
      min 0 (wt d.val + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) - w')
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree θ)
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree θ)
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree θ) r),
    (∀ (d : Wdeg) (k : ℤ), s ∣ k → wt (chamberIndex d k) = wt d.val + k * (if Even (r : ℤ) then -2 else -1)) →
    (∀ {F' : Type} [TopologicalSpace F'] (baseWt w' : ℤ)
      (f : (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
      (∀ mJ z q, ((f mJ).coeff z) q ≠ 0 → baseWt + mJ.sum (fun a e => (e : ℤ) * θ a) + 2 * (z : ℤ) + q = w') →
      ∀ (m : K →₀ ℕ) (z q : ℕ),
        ((finiteSliceRestrictionCoefficient p coordinates f m).coeff z) q ≠ 0 →
        baseWt + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) + 2 * (z : ℤ) + q = w') →
    ∀ w : ℤ, ∃ aVecOf φVecOf : G.1 w → K → RW,
    (∀ u d m k, k < loBound w d m →
      (if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m else 0) = 0) ∧
    (∀ u i d m k z, coefW (aVecOf u i) d m k z =
      if 0 ≤ z ∧ s ∣ k then sgn m (degNat i) *
        bXt.repr ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m).coeff z.toNat) i
      else 0) ∧
    (∀ u (i : IX) d m k z, coefW (φVecOf u (.inl i)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.baseValue w u (d.val, k) mJ) m).coeff z.toNat) i.1) i.2
      else 0) ∧
    (∀ u (l : Fin (r - 1)) (i : IZ) d m k z, coefW (φVecOf u (.inr ⟨i.1, l, i.2⟩)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w u (d.val, k) mJ) m).coeff z.toNat)) i.1) i.2
      else 0) ∧
    (∀ u1 u2 : G.1 w, aVecOf (u1 + u2) = aVecOf u1 + aVecOf u2) ∧
    (∀ u1 u2 : G.1 w, φVecOf (u1 + u2) = φVecOf u1 + φVecOf u2) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K IX IZ p uX uZ Xt cn Λ lat Wdeg eW RW coefW sgn J θ chamber laurent
    chamberDegree laurentDegree G coordinates s degNat sliceDeg wt Ct sNat sub incl la
    chamberIndex loBound maps hwt_chamber hR_homog w
  obtain ⟨-, heW_fin⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  have hlo_blowup : ∀ (u : G.1 w) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      k < loBound w d m →
      (if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m else 0) = 0 := by
    intro u d m k hk
    by_cases hsk : s ∣ k
    · rw [if_pos hsk]
      ext z q
      by_contra hne
      have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem w u)).2.2
      have hdeg := hR_homog (wt (chamberIndex d k)) w
        (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ)
        (fun mJ z' q' hq' => hmem (chamberIndex d k, 0) mJ z' q' hq') m z q hne
      rw [hwt_chamber d k hsk] at hdeg
      dsimp only [loBound] at hk
      split_ifs at hdeg <;> omega
    · rw [if_neg hsk]
  have hlo_base : ∀ (u : G.1 w) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      k < loBound w d m →
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.baseValue w u (d.val, k) mJ) m = 0 := by
    intro u d m k hk
    ext z q
    by_contra hne
    have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.baseValue_mem w u)).2.2
    have hdeg := hR_homog (laurentDegree (d.val, k)) w
      (fun mJ => maps.baseValue w u (d.val, k) mJ)
      (fun mJ z' q' hq' => hmem (d.val, k) mJ z' q' hq') m z q hne
    dsimp only [laurentDegree, loBound, wt] at hdeg hk
    split_ifs at hdeg <;> omega
  have hlo_center : ∀ (l : Fin (r - 1)) (u : G.1 w) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      k < loBound (w - r) d m →
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.centerValue l w u (d.val, k) mJ) m = 0 := by
    intro l u d m k hk
    ext z q
    by_contra hne
    have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.centerValue_mem l w u)).2.2
    have hdeg := hR_homog (laurentDegree (d.val, k)) (w - r)
      (fun mJ => maps.centerValue l w u (d.val, k) mJ)
      (fun mJ z' q' hq' => hmem (d.val, k) mJ z' q' hq') m z q hne
    dsimp only [laurentDegree, loBound, wt] at hdeg hk
    split_ifs at hdeg <;> omega
  have hR_not_sq : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f : (J →₀ ℕ) → M) (m : K →₀ ℕ),
      ¬ OddSquarefree p m → finiteSliceRestrictionCoefficient p coordinates f m = 0 := by
    intro M _ _ f m hm
    rw [finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_eq_zero fun mJ _ => ?_
    rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, zero_smul]
  let aVecOf (u : G.1 w) (i : K) : RW :=
    rwOfPolyFamily p eW heW_fin
      (fun d m k => if s ∣ k then
        sgn m (degNat i) • polyMapLinear (bXt.coord i)
          (finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m)
        else 0)
      (fun d m k hm => by
        split_ifs with hsk
        · rw [hR_not_sq _ m hm, polyMapLinear_zero, smul_zero]
        · rfl)
      (fun d m => ⟨loBound w d m, fun k hk => by
        have h0 := hlo_blowup u d m k hk
        by_cases hsk : s ∣ k
        · rw [ite_eq_left hsk] at h0 ⊢; rw [h0, polyMapLinear_zero, smul_zero]
        · rw [ite_eq_right hsk]⟩)
  let φVecOf (u : G.1 w) (i : K) : RW :=
    match i with
    | .inl iX =>
      rwOfPolyFamily p eW heW_fin
        (fun d m k =>
          sgn m iX.1 • polyMapLinear
            (((bX iX.1).coord iX.2).comp (DirectSum.component ℂ ℕ
              (fun q => (Hℂ (TopCat.of (ComplexPoint X.over)) q : Type)) iX.1))
            (finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.baseValue w u (d.val, k) mJ) m))
        (fun d m k hm => by rw [hR_not_sq _ m hm, polyMapLinear_zero, smul_zero])
        (fun d m => ⟨loBound w d m, fun k hk => by
          rw [hlo_base u d m k hk, polyMapLinear_zero, smul_zero]⟩)
    | .inr iZ =>
      rwOfPolyFamily p eW heW_fin
        (fun d m k =>
          sgn m iZ.1 • polyMapLinear
            ((((bZ iZ.1).coord iZ.2.2).comp
              (DirectSum.component ℂ ℕ
                (fun q => (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q : Type)) iZ.1)).comp
              (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)).toLinearMap)
            (finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.centerValue iZ.2.1 w u (d.val, k) mJ) m))
        (fun d m k hm => by rw [hR_not_sq _ m hm, polyMapLinear_zero, smul_zero])
        (fun d m => ⟨loBound (w - r) d m, fun k hk => by
          rw [hlo_center iZ.2.1 u d m k hk, polyMapLinear_zero, smul_zero]⟩)
  have haVec_coeff : ∀ (u : G.1 w) i d m k z, coefW (aVecOf u i) d m k z =
      if 0 ≤ z ∧ s ∣ k then
        sgn m (degNat i) * bXt.repr ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m).coeff z.toNat) i
      else 0 := by
    intro u i d m k z
    dsimp only [coefW, aVecOf]
    rw [rwOfPolyFamily_coeff]
    by_cases hz : 0 ≤ z <;> by_cases hsk : s ∣ k
    · simp [hz, hsk, polyMapLinear_coeff, Module.Basis.coord_apply, AddMonoidAlgebra.coeff_smul_apply]
    · simp [hz, hsk]
    · simp [hz, hsk]
    · simp [hz, hsk]
  have hφVec_inl : ∀ (u : G.1 w) (i : IX) d m k z, coefW (φVecOf u (.inl i)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.baseValue w u (d.val, k) mJ) m).coeff z.toNat) i.1) i.2
      else 0 := by
    intro u i d m k z
    dsimp only [coefW, φVecOf]
    rw [rwOfPolyFamily_coeff]
    by_cases hz : 0 ≤ z
    · simp only [hz, ite_true, polyMapLinear_coeff, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, LinearMap.comp_apply, Module.Basis.coord_apply]
      rfl
    · simp [hz]
  have hφVec_inr : ∀ (u : G.1 w) (l : Fin (r - 1)) (i : IZ) d m k z,
      coefW (φVecOf u (.inr ⟨i.1, l, i.2⟩)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w u (d.val, k) mJ) m).coeff z.toNat)) i.1) i.2
      else 0 := by
    intro u l i d m k z
    dsimp only [coefW, φVecOf]
    rw [rwOfPolyFamily_coeff]
    by_cases hz : 0 ≤ z
    · simp only [hz, ite_true, polyMapLinear_coeff, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Module.Basis.coord_apply]
      rfl
    · simp [hz]
  have haVec_add : ∀ u1 u2 : G.1 w, aVecOf (u1 + u2) = aVecOf u1 + aVecOf u2 := by
    intro u1 u2; funext i
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
      HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_))
    show coefW (aVecOf (u1 + u2) i) d m k z = coefW (aVecOf u1 i + aVecOf u2 i) d m k z
    have hadd_w : ∀ l mJ, maps.blowupValue w (u1 + u2) l mJ =
        maps.blowupValue w u1 l mJ + maps.blowupValue w u2 l mJ := fun l mJ => by
      have h1 : maps.blowupValue w (u1 + u2) = maps.blowupValue w u1 + maps.blowupValue w u2 := by
        rw [← FourierProjectionMaps.blowup_eq_blowupValue, map_add, map_add, Submodule.coe_add,
          FourierProjectionMaps.blowup_eq_blowupValue, FourierProjectionMaps.blowup_eq_blowupValue]
      exact congrFun (congrFun h1 l) mJ
    have hcoef_add : coefW (aVecOf u1 i + aVecOf u2 i) d m k z =
        coefW (aVecOf u1 i) d m k z + coefW (aVecOf u2 i) d m k z := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [haVec_coeff, hcoef_add, haVec_coeff, haVec_coeff]
    split_ifs with hcond
    · have hR_add : finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w (u1 + u2) (chamberIndex d k, 0) mJ) m =
          finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.blowupValue w u1 (chamberIndex d k, 0) mJ) m +
          finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.blowupValue w u2 (chamberIndex d k, 0) mJ) m := by
        simp_rw [finiteSliceRestrictionCoefficient_def, hadd_w, smul_add, Finset.sum_add_distrib]
      rw [hR_add, Polynomial.coeff_add, map_add, Finsupp.add_apply, mul_add]
    · simp
  have hφVec_add : ∀ u1 u2 : G.1 w, φVecOf (u1 + u2) = φVecOf u1 + φVecOf u2 := by
    intro u1 u2; funext i
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
      HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_))
    show coefW (φVecOf (u1 + u2) i) d m k z = coefW (φVecOf u1 i + φVecOf u2 i) d m k z
    have hcoef_add : coefW (φVecOf u1 i + φVecOf u2 i) d m k z =
        coefW (φVecOf u1 i) d m k z + coefW (φVecOf u2 i) d m k z := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
        HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    cases i with
    | inl iX =>
      have hadd_w : ∀ l mJ, maps.baseValue w (u1 + u2) l mJ =
          maps.baseValue w u1 l mJ + maps.baseValue w u2 l mJ := fun l mJ => by
        have h1 : maps.baseValue w (u1 + u2) = maps.baseValue w u1 + maps.baseValue w u2 := by
          rw [← FourierProjectionMaps.base_eq_baseValue, map_add, map_add, Submodule.coe_add,
            FourierProjectionMaps.base_eq_baseValue, FourierProjectionMaps.base_eq_baseValue]
        exact congrFun (congrFun h1 l) mJ
      rw [hφVec_inl, hcoef_add, hφVec_inl, hφVec_inl]
      split_ifs with hz
      · have hR_add : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.baseValue w (u1 + u2) (d.val, k) mJ) m =
            finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.baseValue w u1 (d.val, k) mJ) m +
            finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.baseValue w u2 (d.val, k) mJ) m := by
          simp_rw [finiteSliceRestrictionCoefficient_def, hadd_w, smul_add, Finset.sum_add_distrib]
        rw [hR_add, Polynomial.coeff_add, DirectSum.add_apply, map_add, Finsupp.add_apply, mul_add]
      · simp
    | inr iZ =>
      rcases iZ with ⟨q, l, iZ⟩
      have hadd_w : ∀ l' mJ, maps.centerValue l w (u1 + u2) l' mJ =
          maps.centerValue l w u1 l' mJ + maps.centerValue l w u2 l' mJ := fun l' mJ => by
        have h1 : maps.centerValue l w (u1 + u2) = maps.centerValue l w u1 + maps.centerValue l w u2 := by
          rw [← FourierProjectionMaps.center_eq_centerValue, map_add, map_add, Submodule.coe_add,
            FourierProjectionMaps.center_eq_centerValue, FourierProjectionMaps.center_eq_centerValue]
        exact congrFun (congrFun h1 l') mJ
      rw [hφVec_inr (u1 + u2) l ⟨q, iZ⟩, hcoef_add, hφVec_inr u1 l ⟨q, iZ⟩, hφVec_inr u2 l ⟨q, iZ⟩]
      split_ifs with hz
      · have hR_add : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w (u1 + u2) (d.val, k) mJ) m =
            finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.centerValue l w u1 (d.val, k) mJ) m +
            finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.centerValue l w u2 (d.val, k) mJ) m := by
          simp_rw [finiteSliceRestrictionCoefficient_def, hadd_w, smul_add, Finset.sum_add_distrib]
        rw [hR_add, Polynomial.coeff_add, map_add, DirectSum.add_apply, map_add,
          Finsupp.add_apply, mul_add]
      · simp
  exact ⟨aVecOf, φVecOf, hlo_blowup, haVec_coeff, hφVec_inl, hφVec_inr, haVec_add, hφVec_add⟩

end HodgeAtoms
