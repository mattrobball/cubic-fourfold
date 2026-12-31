module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients.finite_homological_support
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.has_pole_along_homogeneous_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.euler_special_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.divisor_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.masterSpecialContactRelation
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.master_exceptional_class_nilpotent
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped BigOperators MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- For the master blowup along a smooth integral centre of codimension at least two with geometric Borel fundamental solution inputs, fix a bulk family, parity choices, vector, degree and monomial. On the special component the corresponding fundamental solution coefficient has no negative powers after multiplication by a power of z and a finite product of powers of λ + k z with k positive. For each such k the degree minus k y belongs to the effective monoid in master lattice coordinates. -/
theorem masterSpecialPoleRecurrence
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj gKir
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool)
        (v : HT) (vOdd : Bool) (δ : D) (m : J →₀ ℕ),
        let coeff : ℤ → HT := fun i =>
          if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd δ m 0
          else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd δ m (-i).toNat
          else 0
        ∃ (K : Finset ℕ) (_ : 0 ∉ K) (e : ℕ) (N : ℕ → ℕ),
          (∀ i : ℤ, i < 0 →
            (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)
              (MvPolynomial.X false ^ e * ∏ j ∈ K,
                (MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false) ^ N j)).sum
              (fun j c => c * (masterBorelRestriction (R := ℂ) X.over I gKir
                (coeff (i - (j : ℤ)))).2.2) = 0) ∧
          ∀ k ∈ K,
            ∃ e : lat.2.1.1,
              lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
                (0, ![0, (k : ℤ), 0]) + e.val := by
  let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj gKir
  letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
  letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim gKir).1 1
  refine fun B cor hgeo {J} _ bulk odd v vOdd δ m => ?_
  obtain ⟨K, hK, e, N, s, k, i, c, hfac, hrel, heff⟩ :=
    masterSpecialContactRelation X I r hr hcodim gKir B cor hgeo δ m.toMultiset.toList.length
  have hres := masterBorelSupportGysin_special_restriction X I r hr hcodim gKir 1
  rw [masterBorelRestriction_apply, mul_one] at hres
  let f : C(_, ComplexPoint W.over) := Point.continuousMap gKir.special
  have hf := masterFixedInclusion_equivariant gKir
    (CategoryTheory.Limits.coprod.inr ≫ CategoryTheory.Limits.coprod.inl)
    (iF := gKir.special) (by simp)
  obtain ⟨u, hu⟩ := (masterExceptionalClass_central_nilpotent X.over I gKir).2.map
    (ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl))
  have hn : (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Bl[X.over,I]) ℂ) Polynomial.X -
      borelCohomologyRingPullback (R := ℂ) f hf E) ^ u = 0 := by
    rw [Polynomial.aeval_X]
    refine (congrArg (fun x => (borelLambda (ComplexPoint Bl[X.over,I]) ℂ - x) ^ u) hres).trans ?_
    rw [sub_sub_cancel]
    exact hu
  refine ⟨K, hK, e * u, fun j => N j * u, ?_, heff⟩
  have recn := genusZeroFundamentalSolution_signed_recurrence (fun _ _ => rfl) f hf δ m s k i c
    Polynomial.X (by simp) E u hn true K e N hfac B bulk odd cor v vOdd
    (pairing_frobenius W B cor hgeo) hrel
  have hrestrict (x : BorelCohomologyRing (ComplexPoint W.over) ℂ) :
      (masterBorelRestriction (R := ℂ) X.over I gKir x).2.2 =
        borelCohomologyRingPullback (R := ℂ) f hf x :=
    congrArg (fun v => v.2.2) (masterBorelRestriction_apply (R := ℂ) X.over I gKir x)
  intro t ht
  simp only [hrestrict]
  exact recn t ht

end HodgeAtoms
