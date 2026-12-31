module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
public import HodgeAtoms.Nodes.def.iritani.fourier_positive_input_weight.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.fixed_divisor_factorizations
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The unit dressed series of the master blowup has Fourier images in the two
chambers and at the center, for every actual equivariant frame. -/
theorem exists_centerStationaryDressedImages
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1) :
    ∃ f bx bt cz,
      MasterFourierDressedSeries X I g N frame.basis frame.degree
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ)
          else 0) f ∧
      MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let J := Fin N ×ₗ ℕ
  let M := J →₀ ℕ
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let F := ComplexPoint W[X.over,I]
  let index (d : D) : lat.2.1.1 :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
  let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
  let θ (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
    fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0
  have hwt0 : wt (0 : D) = 0 := by
    have hcurve0 : masterBlowupCurveEquiv X.over I ((0 : D).val) = 0 := by
      simpa using (masterBlowupCurveEquiv X.over I).map_zero
    simp [wt, hcurve0]
  have hp : FourierPositiveInputWeight wt θ frame.degree (frame.degree one) p := by
    rw [fourierPositiveInputWeight_iff]
    constructor
    · intro d m hm
      by_cases h : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨j, _, hj⟩ := hm
        simp at hj
      · simp [p, h]
    · intro d m a z k hcoeff
      by_cases h : d = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hsingle : p 0 0 (a, z) =
            if a = one ∧ z = 0 then (1 : Polynomial ℂ) else 0 := by
          dsimp only [p]
          rw [if_pos ⟨rfl, rfl⟩, Finsupp.single_apply]
          by_cases had : a = one ∧ z = 0
          · obtain ⟨rfl, rfl⟩ := had
            simp
          · have hne : (one, 0) ≠ (a, z) := fun h =>
              had ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
            simp [hne, had]
        rw [hsingle] at hcoeff
        split_ifs at hcoeff with h_eq
        · obtain ⟨ha, hz⟩ := h_eq
          subst ha
          subst hz
          have hk : k = 0 := by
            by_contra hk
            apply hcoeff
            simp [Polynomial.coeff_one, hk]
          subst hk
          simp [hwt0]
        · exact absurd hcoeff (by simp)
      · have hpzero : p d m = 0 := by simp [p, h]
        rw [hpzero] at hcoeff
        simp at hcoeff
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  obtain ⟨R, hR⟩ :=
    exists_masterFourierDressedSeries_of_weight X I r hr codimension g ω N
      frame.basis frame.degree frame.homogeneous (frame.degree one) p hp
  let f : D → M → LocalizedBorelLoopCohomology F ℂ :=
    fun d m => (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff
      (index d)
  have hDress : MasterFourierDressedSeries X I g N frame.basis frame.degree p f := hR
  obtain ⟨_, _, _, hAll⟩ :=
    fixedDivisorFactorizations X I r hr codimension g N frame.basis one frame.degree
      hone frame.homogeneous
  obtain ⟨bx, bt, hbx, hbt_exc, _, _, _, _, _, _⟩ := hAll f hDress
  obtain ⟨exc, hexc_val, hbt⟩ := hbt_exc
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  let restriction := masterBorelRestrictionHom X.over I g
  have hseries_exists : ∀ d m, ∃ e : LaurentSeries
      (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
      CenterInverseLambdaExpansion FZ (restriction (f d m)).2.1 e := fun d m =>
    exists_centerInverseLambdaExpansion FZ (restriction (f d m)).2.1
  let series : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)) :=
    fun d m => Classical.choose (hseries_exists d m)
  have hseries : ∀ d m, CenterInverseLambdaExpansion FZ (restriction (f d m)).2.1 (series d m) :=
    fun d m => Classical.choose_spec (hseries_exists d m)
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let cz : Fin (r - 1) → (Λ × ℤ) → M → ℤ →
      OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ :=
    fun j l m z =>
      ∑ᶠ d : D, if coord d = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
      else 0
  have hinj_lat : Function.Injective
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.1 := by
    have h1 := (equivariantCurveLattice_coordinates ℂ X.over I r hr codimension _ g).1
    have hfun : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials
        ℂ X.over I r hr codimension _ g).2.1 =
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism.blowupCurveCoordinateHomomorphism
          ℂ X.over I r hr codimension _ g).1 :=
      AddMonoidHom.ext fun δ => by
        rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
          ℂ X.over I r hr codimension _ g δ,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowupCurveCoordinateHomomorphism_apply
            ℂ X.over I r hr codimension _ g δ]
    rw [h1, hfun]
    exact HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective
      ℂ X.over I r hr codimension _ g
  have hinj_coord : Function.Injective coord := by
    intro a b hab
    have h2 : lat.1.2.1 (masterBlowupCurveEquiv X.over I a.val) =
        lat.1.2.1 (masterBlowupCurveEquiv X.over I b.val) := hab
    have h3 := hinj_lat h2
    have h4 : a.val = b.val := by
      have h5 := congrArg (⇑(masterBlowupCurveEquiv X.over I).symm) h3
      simpa using h5
    exact Subtype.ext h4
  have hcz_spec : ∀ j (l : Λ × ℤ) m z,
      (Function.support fun d : D => if coord d = l.1 then
        ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
      else 0).Finite ∧ cz j l m z =
        ∑ᶠ d : D, (if coord d = l.1 then
          ((masterCenterChernGaussian X I r hr codimension j (series d m)).coeff l.2).coeff z
        else 0) := by
    intro j l m z
    constructor
    · by_cases hexd : ∃ d : D, coord d = l.1
      · obtain ⟨d0, hd0⟩ := hexd
        have hduniq : ∀ d : D, coord d = l.1 → d = d0 := fun d hd => hinj_coord (hd.trans hd0.symm)
        refine (Set.finite_singleton d0).subset fun d hd => ?_
        by_contra hdne
        simp only [Function.mem_support] at hd
        exact hd (ite_eq_right (fun h => hdne (hduniq d h)))
      · refine Set.finite_empty.subset fun d hd => ?_
        simp only [Function.mem_support] at hd
        exact hd (ite_eq_right (fun h => hexd ⟨d, h⟩))
    · rfl
  refine ⟨f, bx, bt, cz, hDress, ?_⟩
  rw [masterFourierImages_def]
  refine ⟨exc, hexc_val, hbx, hbt, series, hseries, ?_⟩
  intro j l m z
  exact hcz_spec j l m z

end HodgeAtoms
