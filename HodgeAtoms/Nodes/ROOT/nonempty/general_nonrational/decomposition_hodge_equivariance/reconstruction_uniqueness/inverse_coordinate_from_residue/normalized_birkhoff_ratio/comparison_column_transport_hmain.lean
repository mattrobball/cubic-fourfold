module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_column_transport_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_low.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_approx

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
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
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

@[blueprint "HodgeAtoms.comparison_column_transport_hmain"]
theorem comparison_column_transport_hmain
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
    let loBound (w' : ℤ) (d : Wdeg) (m : K →₀ ℕ) : ℤ :=
      min 0 (wt d.val + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) - w')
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
    CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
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
    ∀ (w : ℤ) (y : G.1 w) (aVecOf φVecOf : G.1 w → K → RW),
    (∀ u d m k, k < loBound w d m →
      (if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m else 0) = 0) →
    (∀ u i d m k z, coefW (aVecOf u i) d m k z =
      if 0 ≤ z ∧ s ∣ k then sgn m (degNat i) *
        bXt.repr ((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w u (chamberIndex d k, 0) mJ) m).coeff z.toNat) i
      else 0) →
    (∀ u (i : IX) d m k z, coefW (φVecOf u (.inl i)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.baseValue w u (d.val, k) mJ) m).coeff z.toNat) i.1) i.2
      else 0) →
    (∀ u (l : Fin (r - 1)) (i : IZ) d m k z, coefW (φVecOf u (.inr ⟨i.1, l, i.2⟩)) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          ((finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w u (d.val, k) mJ) m).coeff z.toNat)) i.1) i.2
      else 0) →
    (∀ u1 u2 : G.1 w, aVecOf (u1 + u2) = aVecOf u1 + aVecOf u2) →
    (∀ u1 u2 : G.1 w, φVecOf (u1 + u2) = φVecOf u1 + φVecOf u2) →
    ∀ (eK : Fin (Fintype.card K) ≃ K)
      (vf : ∀ a : Fin (Fintype.card K), G.1 (sliceDeg (eK a)))
      (hvf_eq : ∀ a, (vf a).val = (wCol (eK a)).val)
      (happrox : ∀ (w' : ℤ) (y' : G.1 w') (k : ℕ), ∃ y0 : G.1 w', y' - y0 ∈ G.2.1 w' k ∧
        ∃ c_f : Fin (Fintype.card K) → Λ → (J →₀ ℕ) → Polynomial ℂ,
          (∀ a, FourierChamberScalarWeight (Ct : Set Λ) wt θ (w' - (sliceDeg (eK a) : ℤ)) (c_f a)) ∧
          ∃ cT_f cLa_f : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
            (∀ a, FourierCoefficientReindex (fun l : Λ => (l, (0 : ℤ))) (c_f a) (cT_f a) ∧
              FourierCoefficientReindex la (c_f a) (cLa_f a)) ∧
            (∃ valT : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
              (∀ a, FourierChamberScalarAction θ (cT_f a)
                (maps.blowup (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valT a)) ∧
              (maps.blowup w' (TauCeti.ModuleTower.toLimQuotients _ _ y0)).val = ∑ a, valT a) ∧
            (∃ valB : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
              (∀ a, FourierChamberScalarAction θ (cLa_f a)
                (maps.base (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valB a)) ∧
              (maps.base w' (TauCeti.ModuleTower.toLimQuotients _ _ y0)).val = ∑ a, valB a) ∧
            ∀ l : Fin (r - 1), ∃ valZ : Fin (Fintype.card K) → (Λ × ℤ) → (J →₀ ℕ) →
              Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ),
              (∀ a, FourierChamberScalarAction θ (cLa_f a)
                (maps.center l (sliceDeg (eK a)) (TauCeti.ModuleTower.toLimQuotients _ _ (vf a))).val (valZ a)) ∧
              (maps.center l w' (TauCeti.ModuleTower.toLimQuotients _ _ y0)).val = ∑ a, valZ a),
    φVecOf y = (Φθ * Ring.inverse Aθ).mulVec (aVecOf y) := by
  refine fun A B C Aθ Φθ hAθ hΦinl hΦinr hIsUnit hAθ_par hΦθ_par maps wCol hmaps hA_col hB_col hC_col
    hcoord_wt hcoord_par hla_inj hla_add hla_chamberIndex hla_eq_iff hwt_chamber hd_last_zero
    w y aVecOf φVecOf hlo_blowup haVec_coeff hφVec_inl hφVec_inr haVec_add hφVec_add
    eK vf hvf_eq happrox => ?_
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
  let loBound (w' : ℤ) (d : Wdeg) (m : K →₀ ℕ) : ℤ :=
    min 0 (wt d.val + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) - w')
  obtain ⟨heW_pos, heW_fin⟩ := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ampleW
  let low (cut : ℕ) (mJ : J →₀ ℕ) : Prop :=
    mJ.sum (fun _ a => a) < cut ∧ ∀ a ∈ mJ.support, a.2 < cut
  let Ψraw : Matrix K K RW := Φθ * Ring.inverse Aθ
  refine mulVec_eq_of_finite_approximation p eW heW_pos heW_fin Ψraw aVecOf φVecOf
    haVec_add hφVec_add (loBound w) y ?_
  intro d0 m0 Kpair
  obtain ⟨e, he_pos, he_fin⟩ :=
    completedFourierProjections_scalar_linear_energy X I r hr codimension g ampleW
  obtain ⟨cut, hcut_eW, hcut_Ct, hcut_low⟩ :=
    finiteSlice_approximation_cut coordinates (fun a => a.2) (eW d0) Kpair
      (fun dk => e (chamberIndex dk.1 dk.2)) m0
  refine (completedFourierProjections_values_low X I r hr codimension g ampleW
    h N frame.basis frame.degree P maps hmaps e he_pos he_fin w cut).elim fun k_fil hk_fil => ?_
  refine (comparison_column_transport_dense X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
      frame P bXt A B C Aθ Φθ hAθ hΦinl hΦinr hIsUnit hAθ_par hΦθ_par maps wCol hmaps
      hA_col hB_col hC_col hcoord_wt hcoord_par hla_inj hla_add hla_chamberIndex hla_eq_iff
      hwt_chamber hd_last_zero w y aVecOf φVecOf hlo_blowup haVec_coeff hφVec_inl hφVec_inr
      haVec_add hφVec_add eK vf hvf_eq happrox k_fil).elim fun y' hy => ?_
  have herr_mem := hy.1
  let err : G.1 w := y - y'
  refine ⟨y', hy.2, ?_, ?_⟩
  · intro i k0 z0
    have hcut_err := (hk_fil err herr_mem).2
    change coefW (φVecOf err i) d0 m0 k0 z0 = 0
    cases i with
    | inl iX =>
      refine (hφVec_inl err iX d0 m0 k0 z0).trans ?_
      by_cases hz : 0 ≤ z0
      · have hR0 : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.baseValue w err (d0.val, k0) mJ) m0 = 0 := by
          rw [finiteSliceRestrictionCoefficient_def]
          refine Finset.sum_eq_zero fun mJ hmJ => ?_
          have h0 := (hcut_err d0 hcut_eW mJ (hcut_low m0 mJ le_rfl hmJ) k0).1
          rw [h0, smul_zero]
        rw [ite_eq_left hz, hR0, Polynomial.coeff_zero, DirectSum.zero_apply, map_zero, Finsupp.zero_apply, mul_zero]
      · exact ite_eq_right hz
    | inr iZ =>
      rcases iZ with ⟨q, l, iZ⟩
      refine (hφVec_inr err l ⟨q, iZ⟩ d0 m0 k0 z0).trans ?_
      by_cases hz : 0 ≤ z0
      · have hR0 : finiteSliceRestrictionCoefficient p coordinates
            (fun mJ => maps.centerValue l w err (d0.val, k0) mJ) m0 = 0 := by
          rw [finiteSliceRestrictionCoefficient_def]
          refine Finset.sum_eq_zero fun mJ hmJ => ?_
          have h0 := (hcut_err d0 hcut_eW mJ (hcut_low m0 mJ le_rfl hmJ) k0).2 l
          rw [h0, smul_zero]
        rw [ite_eq_left hz, hR0, Polynomial.coeff_zero, map_zero, DirectSum.zero_apply, map_zero,
          Finsupp.zero_apply, mul_zero]
      · exact ite_eq_right hz
  · intro j d m k hpm_le hk
    refine LaurentPolynomial.ext fun z' => ?_
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    change coefW (aVecOf err j) d m k z' = 0
    refine (haVec_coeff err j d m k z').trans ?_
    by_cases hcond : 0 ≤ z' ∧ s ∣ k
    · have hR0 : finiteSliceRestrictionCoefficient p coordinates
          (fun mJ => maps.blowupValue w err (chamberIndex d k, 0) mJ) m = 0 := by
        rcases hk with hk2 | hmemK
        · have h0 := hlo_blowup err d m k hk2
          rw [ite_eq_left hcond.2] at h0
          exact h0
        · have hR0 : finiteSliceRestrictionCoefficient p coordinates
              (fun mJ => maps.blowupValue w err (chamberIndex d k, 0) mJ) m = 0 := by
            rw [finiteSliceRestrictionCoefficient_def]
            refine Finset.sum_eq_zero fun mJ hmJ => ?_
            by_cases hCt : chamberIndex d k ∈ Ct
            · have h0 := (hk_fil err herr_mem).1 (chamberIndex d k) hCt
                (hcut_Ct (d, k) hmemK) mJ (hcut_low m mJ hpm_le hmJ)
              rw [h0, smul_zero]
            · have h0 := (mem_fourierTargetPositivePiece_iff.mp
                (maps.blowupValue_mem w err)).1 (chamberIndex d k, 0) mJ
                (Or.inl fun hmem => hCt hmem.1)
              rw [h0, smul_zero]
          exact hR0
      rw [ite_eq_left hcond, hR0, Polynomial.coeff_zero, map_zero, Finsupp.zero_apply, mul_zero]
    · exact ite_eq_right hcond

end HodgeAtoms
