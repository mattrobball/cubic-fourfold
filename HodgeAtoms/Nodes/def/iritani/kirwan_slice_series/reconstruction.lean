module
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.admissible_coordinate_inverse_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ramified_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public section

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

/-- A homogeneous family of coordinates which starts with the identity has at most one admissible
inverse. -/
private theorem admissibleInverse_unique {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hpos : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite) (T V V' : K → 𝒮(p,e,LaurentSeries ℂ))
    (h0 : ∀ i, ((T i).coeff 0).coeff 0 = 0)
    (h1 : ∀ i j, ((T i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0)
    (g : D → ℤ) (hg : ∀ d, Even (g d)) (w : K → ℤ) (hw : ∀ i, (w i : ZMod 2) = p i)
    (hwt : ∀ i d (m : K →₀ ℕ) (k : ℤ),
      g d - 2 * k + m.sum (fun j a => (a : ℤ) * (2 - w j)) ≠ 2 - w i →
        (((T i).coeff d).coeff m).coeff k = 0)
    (hV : IsAdmissibleCoordinateInverse p e T V) (hV' : IsAdmissibleCoordinateInverse p e T V') :
    V = V' := by
  refine (isAdmissibleCoordinateInverse_existsUnique p e hpos hfin T h0 h1 ?_).unique hV hV'
  intro i d m hn
  by_contra hbad
  refine hn (HahnSeries.ext (funext fun k => ?_))
  rw [HahnSeries.coeff_zero]
  exact hwt i d m k fun he =>
    hbad ((oddDegree_eq_of_weight p w hw m (g d) _ (w i) (hg d) he).trans (hw i))

/-- The restriction of the finite slice series to the curve classes of the base is part of the
reconstruction input of the blowup: coordinates from `U`, comparison matrix from `ΨW`, and the
normalized descendant matrices of the base and of the center. -/
theorem IsKirwanSliceSeries.exists_reconstruction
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
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
      (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) i)
    (V U : Idx(ιX,ιZ,r) → 𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW),LaurentSeries ℂ))
    (ΨW : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮((Sum.elim (fun i => (i.1 : ZMod 2)) (fun i => (i.1 : ZMod 2)) :
        Idx(ιX,ιZ,r) → ZMod 2),(masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW),
        LaurentSeries (LaurentPolynomial ℂ)))
    (hS : IsKirwanSliceSeries X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt V U ΨW) :
    ∃ curve : effectiveNumericalCurveClasses X.structureMap →
        (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      (∀ d, (curve d).val = (d.val, 0)) ∧
    ∃ coords Ψ M, IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ
        hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M ∧
      (∀ i d m k, (((coords i).coeff d).coeff m).coeff k =
        if ((if Even r then 1 else 2 : ℕ) : ℤ) ∣ k then
          (((U i).coeff (curve d)).coeff m).coeff (k / ((if Even r then 1 else 2 : ℕ) : ℤ)) else 0) ∧
      ∀ i j d m k z, ((((Ψ i j).coeff d).coeff m).coeff k).coeff z =
        ((((ΨW i j).coeff (curve d)).coeff m).coeff k).coeff z := by
  obtain ⟨coords, Ψ', M, hI⟩ := iritaniReconstructionInputSeries_exists X I r hr codimension g ampleX
    ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hXt
  obtain ⟨curve, hcurve, hT, -, hrest⟩ := (iritaniReconstructionInputSeries_def X I r hr codimension
    g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ' M).mp hI
  obtain ⟨V', U', hV', hU', hco, -⟩ := (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hT
  let p : Idx(ιX,ιZ,r) → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hi := finiteSliceNormalizedSeries_blowup_initial X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  have hw := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hXt ampleW
  let deg : Idx(ιX,ιZ,r) → ℤ :=
    Sum.elim (fun i => i.1) (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hdeg : ∀ a, (deg a : ZMod 2) = p a := by
    rintro (i | i)
    · exact Int.cast_natCast _
    · show (((i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2 : ℤ) : ZMod 2) = (i.1 : ZMod 2)
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, add_zero]
  have hVV : V' = V := admissibleInverse_unique p _ hen.1 hen.2 _ V' V hi.1 hi.2
    (fun d => lat.1.2.2.2 d.val)
    (fun d => equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g d.val)
    deg hdeg hw.1 hV' hS.inverse
  have hUU : ∀ i, U' i = U i := fun i =>
    NovikovSuperSubstitution_unique_output _ _ V _ _ _ (hVV ▸ hU' i) (hS.substitution i)
  have hf := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2
  let Ψ : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮(p,((ampleCurveEnergy X.structureMap ampleX).comp
        (effectiveNumericalCurveClasses X.structureMap).subtype),
        LaurentSeries (LaurentPolynomial ℂ)) := Matrix.of fun i j =>
    ⟨fun d => (ΨW i j).coeff (curve d), fun c => (hf c).subset fun _ h => h.2⟩
  obtain ⟨A, B, C, Aθ, Φθ, Tθ, Vθ, hc, hTθ, hVθ, ha, hx, hz, hu, hs⟩ := hS.comparison
  refine ⟨curve, hcurve, coords, Ψ, M, (iritaniReconstructionInputSeries_def X I r hr codimension
    g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mpr
    ⟨curve, hcurve, hT, ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, hTθ, hVθ, ha, hx, hz, hu, hs,
      fun _ _ _ _ _ _ => rfl⟩, hrest⟩, fun i d m k => ?_, fun _ _ _ _ _ _ => rfl⟩
  exact (hco i d m k).trans (by rw [hUU i])

end HodgeAtoms
