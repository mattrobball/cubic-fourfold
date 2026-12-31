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
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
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

theorem comparison_column_transport_frame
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
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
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
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ (A : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ))
      (B : K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (C : Fin (r - 1) → K → Wdeg → (K →₀ ℕ) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ))
      (Aθ Φθ : Matrix K K RW),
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
    (∀ i (d : Wdeg) n k,
      let v := Sum.elim cX cZ i
      let chamberIndex : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
      A i d n k = (if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.blowupValue q (word q (v q)) (chamberIndex, 0) m) n else 0) ∧
      B i d n k = finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.baseValue q (word q (v q)) (d.val, k) m) n ∧
      ∀ j, C j i d n k = finiteSliceRestrictionCoefficient p coordinates
        (fun m => ∑ q ∈ v.support,
          maps.centerValue j q (word q (v q)) (d.val, k) m) n) →
    let degNat : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let sliceDeg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let wt := lat.1.2.2.2
    let Ct := lat.2.1.2.2
    let sNat : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let sub := blowupSubstitutionCoordinates N₁[X.over] sNat
    let incl (l : Λ) : Λ × ℤ := (l, 0)
    let la (l : Λ) : Λ × ℤ := (sub.1 l, sub.2 l)
    let chamberIndex (d : Wdeg) (k : ℤ) : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
    (∀ (l : Λ) (d : Wdeg) (k : ℤ), la l = (d.val, k) ↔ s ∣ k ∧ l = chamberIndex d k) →
    (∀ l : Λ, Even (wt l)) →
    (∀ {F' : Type} [TopologicalSpace F'] (baseWt w' : ℤ)
      (f : (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
      (∀ mJ z q, ((f mJ).coeff z) q ≠ 0 → baseWt + mJ.sum (fun a e => (e : ℤ) * θ a) + 2 * (z : ℤ) + q = w') →
      ∀ (m : K →₀ ℕ) (z q : ℕ),
        ((finiteSliceRestrictionCoefficient p coordinates f m).coeff z) q ≠ 0 →
        baseWt + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) + 2 * (z : ℤ) + q = w') →
    (∀ i j d m, ((Aθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2) ∧
    (∀ i j d m, ((Φθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2) ∧
    ∃ wCol : ∀ j : K, G.1 (sliceDeg j),
    (∀ j d m k, A j d m k =
      if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d k, 0) mJ) m else 0) ∧
    (∀ j d m k, B j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.baseValue (sliceDeg j) (wCol j) (d.val, k) mJ) m) ∧
    (∀ l j d m k, C l j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.centerValue l (sliceDeg j) (wCol j) (d.val, k) mJ) m) ∧
    ∃ (eK : Fin (Fintype.card K) ≃ K)
      (vf : ∀ a : Fin (Fintype.card K), G.1 (sliceDeg (eK a))),
      ( ∀ a, (vf a).val = (wCol (eK a)).val) ∧
      ( ∀ (w' : ℤ) (y' : G.1 w') (k : ℕ), ∃ y0 : G.1 w', y' - y0 ∈ G.2.1 w' k ∧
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
              (maps.center l w' (TauCeti.ModuleTower.toLimQuotients _ _ y0)).val = ∑ a, valZ a) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : ConnectedSpace X.over.left := inferInstance
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K IX IZ p uX uZ Xt cn Λ lat Wdeg eW RW coefW sgn J θ chamber laurent
    chamberDegree laurentDegree G coordinates s c cX cZ hXt A B C Aθ Φθ hAθ hΦinl hΦinr
    maps word hmaps hword hABC degNat sliceDeg wt Ct sNat sub incl la chamberIndex
    hla_eq_iff hwt_even hR_homog
  have hsum_mod2 : ∀ m : K →₀ ℕ,
      (m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ)))) % 2 = (TauCeti.oddDegree p m : ℤ) % 2 :=
    fun m => sum_mod2_sliceDeg m
  have hslice_mod2 : ∀ j : K, sliceDeg j % 2 = degNat j % 2 := fun j => by
    cases j with
    | inl _ => rfl
    | inr _ => dsimp [sliceDeg, degNat]; omega
  have hcol_supp : ∀ j : K, (Sum.elim cX cZ j).support ⊆ {sliceDeg j} := fun j q hq => by
    rw [Finset.mem_singleton]
    by_contra hne
    have h0 : (Sum.elim cX cZ j) q = 0 := by
      cases j with
      | inl iX =>
        dsimp only [sliceDeg, cX, Sum.elim] at hne ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hne
      | inr iZ =>
        dsimp only [sliceDeg, cZ, Sum.elim] at hne ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hne
    exact DFinsupp.mem_support_iff.mp hq h0
  have hcol_kirwan : ∀ j : K,
      ConcreteCategory.hom (kirwanMapXTilde h (sliceDeg j)) ((Sum.elim cX cZ j) (sliceDeg j)) =
        (bXt j) (sliceDeg j) := by
    intro j
    have hs := finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ hUnitX hUnitZ j
    rw [hXt j, finiteSliceKirwanClasses_def]
    dsimp only
    rw [hs]
    cases j with
    | inl iX =>
      dsimp only [sliceDeg, cX, Sum.elim]
      have h1 := congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ => x iX.1)
        (masterKirwanMapTotal_apply_of X.over I g h iX.1 (c.1 iX.1 iX.2))
      rw [h1, DirectSum.of_eq_same]
      exact (@DirectSum.of_eq_same ℕ
        (fun q => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type))
        _ instDecidableEqNat iX.1 ((kirwanMapXTilde h iX.1).hom (c.1 iX.1 iX.2))).symm
    | inr iZ =>
      dsimp only [sliceDeg, cZ, Sum.elim]
      have h1 := congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ =>
          x (2 * iZ.2.1.val + iZ.1 + 2))
        (masterKirwanMapTotal_apply_of X.over I g h (2 * iZ.2.1.val + iZ.1 + 2)
          (c.2.1 iZ.1 iZ.2.1 iZ.2.2))
      rw [h1, DirectSum.of_eq_same]
      exact (@DirectSum.of_eq_same ℕ
        (fun q => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type))
        _ instDecidableEqNat (2 * iZ.2.1.val + iZ.1 + 2)
        ((kirwanMapXTilde h (2 * iZ.2.1.val + iZ.1 + 2)).hom (c.2.1 iZ.1 iZ.2.1 iZ.2.2))).symm
  have hcol_mem : ∀ j : K, sliceDeg j ∈ (Sum.elim cX cZ j).support := by
    intro j
    rw [DFinsupp.mem_support_iff]
    intro h0
    have hkir0 : (bXt j) (sliceDeg j) = 0 := by
      rw [← hcol_kirwan j, h0, map_zero]; rfl
    apply bXt.ne_zero j
    ext q
    by_cases hq : q = sliceDeg j
    · subst hq; exact hkir0
    · rw [hXt j]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ j q hq
  have hcol_supp_eq : ∀ j : K, (Sum.elim cX cZ j).support = {sliceDeg j} := fun j =>
    Finset.Subset.antisymm (hcol_supp j) (Finset.singleton_subset_iff.mpr (hcol_mem j))
  let wCol (j : K) : G.1 (sliceDeg j) := word (sliceDeg j) ((Sum.elim cX cZ j) (sliceDeg j))
  have hA_col : ∀ j d m k, A j d m k =
      if s ∣ k then finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d k, 0) mJ) m else 0 := by
    intro j d m k
    rw [(hABC j d m k).1]
    split_ifs with hsk
    · congr 1; funext mJ; rw [hcol_supp_eq j, Finset.sum_singleton]
    · rfl
  have hB_col : ∀ j d m k, B j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.baseValue (sliceDeg j) (wCol j) (d.val, k) mJ) m := by
    intro j d m k
    rw [(hABC j d m k).2.1]
    congr 1; funext mJ; rw [hcol_supp_eq j, Finset.sum_singleton]
  have hC_col : ∀ l j d m k, C l j d m k =
      finiteSliceRestrictionCoefficient p coordinates
        (fun mJ => maps.centerValue l (sliceDeg j) (wCol j) (d.val, k) mJ) m := by
    intro l j d m k
    rw [(hABC j d m k).2.2 l]
    congr 1; funext mJ; rw [hcol_supp_eq j, Finset.sum_singleton]
  have hAθ_par : ∀ i j d m, ((Aθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2 := by
    intro i j d m hne
    have hex : ∃ k z : ℤ, coefW (Aθ i j) d m k z ≠ 0 := by
      by_contra h0; push Not at h0
      apply hne
      exact HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => h0 k z)
    obtain ⟨k, z, hkz⟩ := hex
    rw [hAθ i j d m k z] at hkz
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte] at hkz
      have hrep : bXt.repr ((A j d m k).coeff z.toNat) i ≠ 0 := right_ne_zero_of_mul hkz
      have hcomp : ((A j d m k).coeff z.toNat) (sliceDeg i) ≠ 0 :=
        directSum_component_ne_zero_of_repr_ne_zero bXt sliceDeg
          (fun β q hq => by
            rw [hXt β]
            exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ β q hq)
          _ i hrep
      rw [hA_col j d m k] at hcomp
      by_cases hsk : s ∣ k
      · simp only [hsk, ↓reduceIte] at hcomp
        have hmem := (mem_fourierTargetPositivePiece_iff.mp (maps.blowupValue_mem (sliceDeg j) (wCol j))).2.2
        have hdeg := hR_homog (wt (chamberIndex d k)) (sliceDeg j)
          (fun mJ => maps.blowupValue (sliceDeg j) (wCol j) (chamberIndex d k, 0) mJ)
          (fun mJ z' q' hq' => hmem (chamberIndex d k, 0) mJ z' q' hq') m z.toNat (sliceDeg i) hcomp
        obtain ⟨tw, htw⟩ := hwt_even (chamberIndex d k)
        have hsm := hsum_mod2 m
        have hsl_i := hslice_mod2 i
        have hsl_j := hslice_mod2 j
        omega
      · simp only [hsk, ↓reduceIte, Polynomial.coeff_zero, DirectSum.zero_apply] at hcomp
        exact absurd rfl hcomp
    · simp only [hz, ↓reduceIte] at hkz; exact absurd rfl hkz
  have hΦθ_par : ∀ i j d m, ((Φθ i j).coeff d).coeff m ≠ 0 →
      (TauCeti.oddDegree p m + degNat i) % 2 = degNat j % 2 := by
    with_reducible_and_instances
      exact comparison_column_transport_Phi_par X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ
        frame P B C Φθ hΦinl hΦinr maps word hmaps hword hB_col hC_col hR_homog hla_eq_iff
  let eK : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let β_f : Module.Basis (Fin (Fintype.card K)) ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) :=
    bXt.reindex eK.symm
  let lifts_f : Fin (Fintype.card K) → H := fun a => Sum.elim cX cZ (eK a)
  let deg_f : Fin (Fintype.card K) → ℕ := fun a => sliceDeg (eK a)
  have hlifts_f : ∀ a q, q ≠ deg_f a → (lifts_f a) q = 0 ∧ (β_f a) q = 0 := by
    intro a q hq
    refine ⟨?_, ?_⟩
    · dsimp only [lifts_f, deg_f] at hq ⊢
      cases h' : eK a with
      | inl iX =>
        rw [h'] at hq
        dsimp only [sliceDeg, cX, Sum.elim] at hq ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hq
      | inr iZ =>
        rw [h'] at hq
        dsimp only [sliceDeg, cZ, Sum.elim] at hq ⊢
        exact DirectSum.of_eq_of_ne _ _ _ hq
    · dsimp only [β_f, deg_f]
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, hXt (eK a)]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ uX uZ (eK a) q hq
  have hkir_f : ∀ a, ConcreteCategory.hom (kirwanMapXTilde h (deg_f a)) ((lifts_f a) (deg_f a)) =
      (β_f a) (deg_f a) := by
    intro a
    dsimp only [β_f, lifts_f, deg_f]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact hcol_kirwan (eK a)
  have hmaps_in := completedFourierProjections_input_data X I r hr codimension g ampleW h N
    frame.basis frame.degree P maps hmaps
  have hframe := by
    with_reducible_and_instances
      exact completedFourierProjections_frame_approximation X I r hr codimension g ampleW h N
        frame.basis one frame.degree hOne frame.homogeneous P hP maps hmaps_in
        (Fintype.card K) β_f lifts_f deg_f hlifts_f hkir_f
  obtain ⟨Rf, vf, hvf, happrox⟩ := hframe
  have hvf_eq : ∀ a : Fin (Fintype.card K), (vf a).val = (wCol (eK a)).val := by
    intro a
    obtain ⟨Rcol, hInCol, hwCol⟩ :=
      hword (sliceDeg (eK a)) ((Sum.elim cX cZ (eK a)) (sliceDeg (eK a)))
    have hlift_eq : lifts_f a = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type))
        (sliceDeg (eK a)) ((Sum.elim cX cZ (eK a)) (sliceDeg (eK a))) := by
      dsimp only [lifts_f]
      refine DFinsupp.ext fun q => ?_
      by_cases hq : q = sliceDeg (eK a)
      · subst hq
        simp only [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hq]
        cases h' : eK a with
        | inl iX =>
          rw [h'] at hq
          dsimp only [sliceDeg, cX, Sum.elim] at hq ⊢
          exact DirectSum.of_eq_of_ne _ _ _ hq
        | inr iZ =>
          rw [h'] at hq
          dsimp only [sliceDeg, cZ, Sum.elim] at hq ⊢
          exact DirectSum.of_eq_of_ne _ _ _ hq
    have hIn_f := (hvf a).1
    dsimp only [deg_f] at hIn_f
    rw [hlift_eq] at hIn_f
    have hReq : Rf a = Rcol := by
      with_reducible_and_instances
        exact masterFourierHomogeneousInput_determined X I r hr codimension g ampleW N
          frame.basis frame.degree (sliceDeg (eK a)) (sliceDeg (eK a)) _ (Rf a) Rcol hIn_f hInCol
    rw [(hvf a).2.1, hReq, ← hwCol]
  with_reducible_and_instances
    exact ⟨hAθ_par, hΦθ_par, wCol, hA_col, hB_col, hC_col, eK, vf, hvf_eq, happrox⟩

end HodgeAtoms
