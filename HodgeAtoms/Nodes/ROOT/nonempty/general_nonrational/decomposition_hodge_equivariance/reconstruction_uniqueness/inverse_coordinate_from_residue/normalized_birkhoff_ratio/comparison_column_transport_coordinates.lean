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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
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

theorem comparison_column_transport_coordinates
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
    (∀ i a, coordinates i a ≠ 0 → θ a = 2 - (sliceDeg i : ℤ)) ∧
    (∀ i a, coordinates i a ≠ 0 → (Odd (θ a) ↔ p i = 1)) ∧
    Function.Injective la ∧
    (∀ l1 l2, la (l1 + l2) = la l1 + la l2) ∧
    (∀ (d : Wdeg) (k : ℤ), s ∣ k → la (chamberIndex d k) = (d.val, k)) ∧
    (∀ (l : Λ) (d : Wdeg) (k : ℤ), la l = (d.val, k) ↔ s ∣ k ∧ l = chamberIndex d k) ∧
    (∀ (d : Wdeg) (k : ℤ), s ∣ k → wt (chamberIndex d k) = wt d.val + k * (if Even (r : ℤ) then -2 else -1)) ∧
    (∀ d : Wdeg, d.val.2 2 = 0) ∧
    (∀ l : Λ, Even (wt l)) ∧
    (∀ {F' : Type} [TopologicalSpace F'] (baseWt w' : ℤ)
      (f : (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
      (∀ mJ z q, ((f mJ).coeff z) q ≠ 0 → baseWt + mJ.sum (fun a e => (e : ℤ) * θ a) + 2 * (z : ℤ) + q = w') →
      ∀ (m : K →₀ ℕ) (z q : ℕ),
        ((finiteSliceRestrictionCoefficient p coordinates f m).coeff z) q ≠ 0 →
        baseWt + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) + 2 * (z : ℤ) + q = w') := by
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
  letI : IsProjective X.over.hom := X.projective
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F H K IX IZ p uX uZ Xt cn Λ lat Wdeg eW RW coefW sgn J θ chamber laurent
    chamberDegree laurentDegree G coordinates s degNat sliceDeg wt Ct sNat sub incl la chamberIndex
  have hs_val : s = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) :=
    ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  have hs_pos : 0 < s := by
    rw [hs_val]
    split_ifs <;> omega
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hwt_even : ∀ l : Λ, Even (wt l) := fun l =>
    equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g l
  have hd_last_zero : ∀ d : Wdeg, d.val.2 2 = 0 := fun d => by
    obtain ⟨δ, -, hδ⟩ := d.2
    rw [← hδ]
    exact (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).2 δ
  have hla_inj : Function.Injective la := by
    intro l1 l2 h12
    have hfst := congrArg Prod.fst h12
    have hsnd := congrArg Prod.snd h12
    dsimp only [la, sub] at hfst hsnd
    rw [(blowupSubstitutionCoordinates_apply _ sNat l1).1,
      (blowupSubstitutionCoordinates_apply _ sNat l2).1] at hfst
    rw [(blowupSubstitutionCoordinates_apply _ sNat l1).2,
      (blowupSubstitutionCoordinates_apply _ sNat l2).2] at hsnd
    have h2 : l1.2 2 = l2.2 2 := mul_left_cancel₀ hs_ne hsnd
    obtain ⟨h1, hvec⟩ := Prod.mk.inj hfst
    have h0 : l1.2 0 = l2.2 0 := by simpa using congrFun hvec 0
    have h1' : l1.2 1 + l1.2 2 = l2.2 1 + l2.2 2 := by simpa using congrFun hvec 1
    apply Prod.ext h1
    funext idx
    fin_cases idx
    · exact h0
    · change l1.2 1 = l2.2 1; omega
    · exact h2
  have hla_add : ∀ l1 l2 : Λ, la (l1 + l2) = la l1 + la l2 := fun l1 l2 => by
    apply Prod.ext (map_add sub.1 l1 l2) (map_add sub.2 l1 l2)
  have hla_chamberIndex : ∀ (d : Wdeg) (k : ℤ), s ∣ k → la (chamberIndex d k) = (d.val, k) := by
    intro d k hk
    dsimp only [la, sub]
    rw [(blowupSubstitutionCoordinates_apply _ sNat (chamberIndex d k)).1,
      (blowupSubstitutionCoordinates_apply _ sNat (chamberIndex d k)).2]
    apply Prod.ext
    · dsimp only
      refine Prod.ext rfl ?_
      funext idx
      fin_cases idx
      · rfl
      · change (d.val.2 1 - k / s) + k / s = d.val.2 1; ring
      · exact (hd_last_zero d).symm
    · exact Int.mul_ediv_cancel' hk
  have hla_eq_iff : ∀ (l : Λ) (d : Wdeg) (k : ℤ),
      la l = (d.val, k) ↔ s ∣ k ∧ l = chamberIndex d k := by
    intro l d k
    constructor
    · intro hlk
      have hk : s ∣ k := by
        have hsnd := congrArg Prod.snd hlk
        dsimp only [la, sub] at hsnd
        rw [(blowupSubstitutionCoordinates_apply _ sNat l).2] at hsnd
        exact ⟨l.2 2, hsnd.symm⟩
      exact ⟨hk, hla_inj (hlk.trans (hla_chamberIndex d k hk).symm)⟩
    · rintro ⟨hk, rfl⟩
      exact hla_chamberIndex d k hk
  have hwt_chamber : ∀ (d : Wdeg) (k : ℤ), s ∣ k →
      wt (chamberIndex d k) = wt d.val + k * (if Even (r : ℤ) then -2 else -1) := by
    intro d k hk
    have hdiff : chamberIndex d k = d.val + (0, ![0, -(k / s), k / s]) := by
      apply Prod.ext
      · change d.val.1 = d.val.1 + 0; exact (add_zero _).symm
      · funext idx; fin_cases idx
        · change d.val.2 0 = d.val.2 0 + 0; ring
        · change d.val.2 1 - k / s = d.val.2 1 + -(k / s); ring
        · change k / s = d.val.2 2 + k / s; rw [hd_last_zero d, zero_add]
    rw [hdiff, map_add]
    have hv := (equivariantCurveLattice_lambda_directions ℂ X.over I r hr codimension _ g).1
      (0, ![0, -(k / s), k / s]) rfl
    change wt d.val + lat.1.2.2.2 (0, ![0, -(k / s), k / s]) = _
    rw [hv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmul : s * (k / s) = k := Int.mul_ediv_cancel' hk
    by_cases he : Even (r : ℤ)
    · have hs_e : s = (r : ℤ) - 1 := by rw [hs_val, if_pos he]
      rw [if_pos he]
      have hlin : 4 * (0 : ℤ) + 2 * (r : ℤ) * -(k / s) + 2 * (k / s) = -2 * (s * (k / s)) := by
        rw [hs_e]; ring
      rw [hlin, hmul]; ring
    · have hs_o : s = 2 * ((r : ℤ) - 1) := by rw [hs_val, if_neg he]
      rw [if_neg he]
      have hlin : 4 * (0 : ℤ) + 2 * (r : ℤ) * -(k / s) + 2 * (k / s) = -(s * (k / s)) := by
        rw [hs_o]; ring
      rw [hlin, hmul]; ring
  have hcoord_wt : ∀ (i : K) (a : J), coordinates i a ≠ 0 → θ a = 2 - (sliceDeg i : ℤ) := by
    intro i a ha
    have h1 := finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ uX uZ N
      frame.basis frame.degree frame.homogeneous i a ha
    cases i with
    | inl iX =>
      dsimp only [θ, sliceDeg, Sum.elim]
      have h2 : (frame.degree a.1 : ℤ) + 2 * (a.2 : ℤ) = (iX.1 : ℤ) := by exact_mod_cast h1
      omega
    | inr iZ =>
      dsimp only [θ, sliceDeg, Sum.elim]
      have h2 : (frame.degree a.1 : ℤ) + 2 * (a.2 : ℤ) = 2 * (iZ.2.1.val : ℤ) + (iZ.1 : ℤ) + 2 := by
        exact_mod_cast h1
      omega
  have hcoord_par : ∀ (i : K) (a : J), coordinates i a ≠ 0 → (Odd (θ a) ↔ p i = 1) := by
    intro i a ha
    rw [hcoord_wt i a ha]
    have hpar_slice : Odd (2 - (sliceDeg i : ℤ)) ↔ degNat i % 2 = 1 := by
      cases i with
      | inl iX =>
        dsimp only [sliceDeg, degNat, Sum.elim]
        constructor <;> intro h'
        · obtain ⟨t, ht⟩ := h'
          have : (iX.1 : ℤ) % 2 = 1 := by omega
          exact_mod_cast this
        · refine ⟨1 - ((iX.1 / 2 : ℕ) : ℤ) - 1, ?_⟩
          have : (iX.1 : ℤ) = 2 * ((iX.1 / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast (by omega : iX.1 = 2 * (iX.1 / 2) + 1)
          omega
      | inr iZ =>
        dsimp only [sliceDeg, degNat, Sum.elim]
        constructor <;> intro h'
        · obtain ⟨t, ht⟩ := h'
          have : (iZ.1 : ℤ) % 2 = 1 := by omega
          exact_mod_cast this
        · refine ⟨-((iZ.2.1.val + iZ.1 / 2 + 1 : ℕ) : ℤ), ?_⟩
          have : (iZ.1 : ℤ) = 2 * ((iZ.1 / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast (by omega : iZ.1 = 2 * (iZ.1 / 2) + 1)
          push_cast; omega
    rw [hpar_slice]
    have hp_iff : p i = 1 ↔ degNat i % 2 = 1 := by
      dsimp only [p, degNat]
      cases i with
      | inl iX =>
        change ((iX.1 : ZMod 2) = 1) ↔ iX.1 % 2 = 1
        rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]
      | inr iZ =>
        change ((iZ.1 : ZMod 2) = 1) ↔ iZ.1 % 2 = 1
        rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]
    exact hp_iff.symm
  have hR_homog : ∀ {F' : Type} [TopologicalSpace F'] (baseWt w' : ℤ)
      (f : (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F' ℂ)),
      (∀ mJ z q, ((f mJ).coeff z) q ≠ 0 → baseWt + mJ.sum (fun a e => (e : ℤ) * θ a) + 2 * (z : ℤ) + q = w') →
      ∀ (m : K →₀ ℕ) (z q : ℕ),
        ((finiteSliceRestrictionCoefficient p coordinates f m).coeff z) q ≠ 0 →
        baseWt + m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) + 2 * (z : ℤ) + q = w' := by
    intro F' _ baseWt w' f hf m z q hne
    rw [finiteSliceRestrictionCoefficient_def, Polynomial.finsetSum_coeff, DirectSum.sum_apply] at hne
    obtain ⟨mJ, -, hmJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Polynomial.coeff_smul, DirectSum.smul_apply] at hmJ
    have hw_ne := left_ne_zero_of_smul hmJ
    have hf_ne := right_ne_zero_of_smul hmJ
    have hsum_eq : mJ.sum (fun a e => (e : ℤ) * θ a) =
        m.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) := by
      let Lc (a : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
        ∑ i, coordinates i a • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
      have hx : ∀ a (n' : K →₀ ℕ), (Lc a).coeff n' ≠ 0 →
          n'.sum (fun i e => (e : ℤ) * (2 - (sliceDeg i : ℤ))) = θ a := by
        intro a n' hn'
        dsimp only [Lc] at hn'
        rw [superCoeff_sum] at hn'
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
        rw [SuperMvPowerSeries.coeff_smul] at hi
        have hci : coordinates i a ≠ 0 := left_ne_zero_of_smul hi
        have hn1 : n' = Finsupp.single i 1 := by
          by_contra hne'
          exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
        rw [hn1, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
        exact (hcoord_wt i a hci).symm
      have h1 := superLinearForms_prod_weight (par := p) (wJ := θ)
        (wK := fun i => 2 - (sliceDeg i : ℤ)) (x := Lc) hx mJ mJ.support.sort m hw_ne
      have hL : (mJ.support.sort.map fun a => (mJ a : ℤ) * θ a).sum =
          mJ.sum (fun a e => (e : ℤ) * θ a) := by
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]; rfl
      rw [hL] at h1
      exact h1.symm
    rw [← hsum_eq]
    exact hf mJ z q hf_ne
  exact ⟨hcoord_wt, hcoord_par, hla_inj, hla_add, hla_chamberIndex, hla_eq_iff,
    hwt_chamber, hd_last_zero, hwt_even, hR_homog⟩

end HodgeAtoms
