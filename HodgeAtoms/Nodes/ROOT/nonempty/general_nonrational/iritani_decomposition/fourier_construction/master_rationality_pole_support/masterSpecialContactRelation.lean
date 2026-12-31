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
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.masterSpecial_chow_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_correlator_of_stage_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_word_expansion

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

/-- For geometric master-space correlators of fixed numerical degree and positive primary arity, let E be the special divisor Gysin class. There is a finite polynomial relation in the last cotangent shift and multiplication by E on the last insertion, after inserting one factor E. Substituting λ for E gives a product of a power of z and powers of λ + k z with positive k such that subtracting k(y) leaves an effective class. -/
theorem masterSpecialContactRelation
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
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim gKir).1 1
    let ev := Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Bl[X.over,I]) ℂ)
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ (δ : D) (n : ℕ),
        ∃ (K : Finset ℕ) (_ : 0 ∉ K) (e : ℕ) (N : ℕ → ℕ)
          (s : Finset ℕ) (k i : ℕ → ℕ) (c : ℕ → Polynomial ℂ),
          algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ)
            (MvPolynomial.X false ^ e * ∏ j ∈ K,
              (MvPolynomial.X true + (j : ℂ) • MvPolynomial.X false) ^ N j) =
            ∑ j ∈ s, Polynomial.monomial (k j) (ev (c j) * ev Polynomial.X ^ i j) ∧
          (∀ q : ℕ, ∀ xs : List HT, xs.length = n + 1 →
            ∀ b : HT, ∑ j ∈ s, c j * cor δ (q + k j) xs (E ^ (i j + 1) * b) = 0) ∧
          ∀ k ∈ K,
            ∃ e : lat.2.1.1,
              lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
                (0, ![0, (k : ℤ), 0]) + e.val := by
  let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj gKir
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir
  let : IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  let E : BorelCohomologyRing (ComplexPoint W.over) ℂ := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim gKir).1 1

  refine fun B cor hgeo δ n => ?_
  let P := fun k : ℕ => ∃ e : lat.2.1.1,
    lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val) =
      (0, ![0, (k : ℤ), 0]) + e.val
  obtain ⟨K, h0, hp, e, N, s, k, i, a, hnat, hrel⟩ :=
    contact_correlator_of_stage_words W δ n E P
      (by
        intro β
        obtain ⟨U, hU, hu, l, p, hw⟩ :=
          masterSpecial_chow_word X I r hr hcodim gKir δ (n+1) β
        exact ⟨U, hU, hu, l, p, fun _ => 1, hw⟩) B cor hgeo
  obtain ⟨hfac, hsign⟩ := contactProduct_borelLoop_expansion (ComplexPoint Bl[X.over,I])
    true K e N s k i a hnat
  refine ⟨K, h0, e, N, s, k, i, _, hfac, ?_, hp⟩
  intro q xs hx b
  apply hsign 0 (fun j => cor δ (q + k j) xs (E ^ (i j + 1) * b))
  simpa only [pow_zero, one_mul] using hrel q xs hx b

end HodgeAtoms
