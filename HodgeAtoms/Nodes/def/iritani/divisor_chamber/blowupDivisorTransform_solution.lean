module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_solution
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.master_input
public import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_restriction
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_factors
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values_exponent
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.blowupLineNormal_data
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.sourceLine_push
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.fixedLine_integral_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_center_normal_first_chern
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exceptional_line_twist_class
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open AlgebraicTopology QRR

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
/-- The exceptional coordinate determines the translation from the
ordinary lattice to the blowup exponents, preserving the original pair. -/
theorem exceptionalCurve_translation {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (π : G →+ H) (exc : G →+ ℤ) :
    let Λ := H × (Fin 3 → ℤ)
    let st : Λ := (0, ![0,0,1])
    ∃ push : G →+ Λ, (∀ d, push d = (π d, ![0, -exc d, 0])) ∧
      ∀ d, (π d, ![0, -exc d, exc d]) = push d - (-exc d) • st := by
  intro Λ st
  let push : G →+ Λ :=
    { toFun := fun d => (π d, ![0, -exc d, 0])
      map_zero' := by
        refine Prod.ext (map_zero π) ?_
        change ![0, -exc 0, 0] = (0 : Fin 3 → ℤ)
        funext k; fin_cases k <;> simp
      map_add' := by
        intro a b
        refine Prod.ext (map_add π a b) ?_
        change ![0, -exc (a+b), 0] = ![0, -exc a, 0] + ![0, -exc b, 0]
        funext k; fin_cases k <;> simp [add_comm] }
  refine ⟨push, fun _ => rfl, ?_⟩
  intro d
  change (π d, ![0, -exc d, exc d]) =
    (π d, ![0, -exc d, 0]) - (-exc d) • ((0, ![0, 0, 1]) : Λ)
  refine Prod.ext ?_ ?_
  · simp
  · funext k; fin_cases k <;> simp


/-- The special inclusion in the master lattice and its translate by the
degree of the Cartier ideal line give the two blowup curve maps. -/
theorem blowupLine_push
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [hcl : IsClosedImmersion g.special.left] :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let st : Λ := (0, ![0, 0, 1])
    let ex := (masterFourierNovikovExponents X I r hr codimension g).2.1
    let exc := degreeOnNumericalQuotient Xt.over.hom g.ordinaryCartier.toInvertibleSheaf.dual
    ∃ push : N₁[Xt.over] →+ Λ,
      (∀ d : effectiveNumericalCurveClasses Xt.structureMap,
        lat.1.2.1 (masterBlowupCurveEquiv X.over I
          (@numericalInclusionPushforward Xt (masterEquivariantTarget X I)
            g.special.left hcl (Over.w g.special) d).val) = push d.val) ∧
      (∀ d : effectiveNumericalCurveClasses Xt.structureMap, push d.val = 0 → d = 0) ∧
      (∀ l, {d : effectiveNumericalCurveClasses Xt.structureMap | push d.val = l}.Finite) ∧
      ∀ d, ex d = push d.val - (-exc d.val) • st := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  intro lat Xt Λ st ex exc
  letI : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π I
  letI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let π := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  obtain ⟨push, heq, htr⟩ := exceptionalCurve_translation π exc
  have he (d) : ex d = push d.val - (-exc d.val) • st :=
    (masterFourierNovikovExponents_blowup_apply X I r hr codimension g d).trans (htr d.val)
  have hel (d) : ex d = push d.val - (push d.val).2 1 • st := by
    rw [he]
    exact congrArg (fun n : ℤ => push d.val - n • st)
      (congrArg (fun l : Λ => l.2 1) (heq d.val).symm)
  obtain ⟨_, h0, hfin, _⟩ := blowupExponentFacts X I r hr codimension g
  refine ⟨push, ?_, ?_, ?_, he⟩
  · intro d
    have h := @fixedLine_push_coord X I _ _ Xt g.special hcl d
    erw [h, heq]
    exact (kirwanFixedComponentCoordinates X.over I r hr codimension _ g).2 d.val
  · intro d hd
    apply h0 d
    change ex d = 0
    erw [hel, hd]
    change (0 : Λ) - (0 : ℤ) • st = 0
    rw [zero_smul ℤ st, sub_zero]
  · intro l
    refine (hfin (l - l.2 1 • st)).subset ?_
    intro d hd
    change push d.val = l at hd
    change ex d = _
    rw [hel, hd]

/-- The exceptional divisor is central and its shift by minus k z
is the pole of the positive normal factor. -/
theorem blowupLine_den
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Ft := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    let R := OrdinaryModeRing Ft
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let L := g.ordinaryCartier.toInvertibleSheaf
    ∃ E : Subalgebra.center ℂ (OrdinaryCohomologyRing Ft ℂ),
      E.val = DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) ∧
      E.val = DirectSum.of _ 2 (algebraicLineBundleComplexFirstChern Xt.over L) ∧
      ∀ k : ℕ+, ∃ c : Subalgebra.center ℂ R,
        masterNormalFactorXt X.over I g k.val = localizedLambda Ft -
          fixedDivisorBorelLaurentEvaluation Ft c.val ∧
        LaurentPolynomial.C E.val - (k.val : R) * LaurentPolynomial.T 1 = c.val := by
  intro Ft
  let : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  let : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  intro R Xt L
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Xt.over.hom
  letI : SmoothOfRelativeDimension d Xt.over.hom := hd
  letI : SecondCountableTopology (ComplexPoint Xt.over) :=
    ComplexPoint.secondCountableTopology (X := Xt.over)
  have hD :
      DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (masterExceptionalDivisorClass X.over I g) =
      DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Xt.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern Xt.over L) := by
    letI : SmoothOfRelativeDimension d (Bl[X.over, I]).hom := hd
    letI : Smooth (Bl[X.over, I]).hom := inferInstanceAs (Smooth Xt.over.hom)
    letI : IsProjective (Bl[X.over, I]).hom :=
      inferInstanceAs (IsProjective Xt.over.hom)
    letI : IsIntegral (Bl[X.over, I]).left :=
      inferInstanceAs (IsIntegral Xt.scheme)
    letI : T2Space (ComplexPoint Bl[X.over, I]) :=
      IsProjective.complexPoint_t2Space (X := Bl[X.over, I])
    letI : SecondCountableTopology (ComplexPoint Bl[X.over, I]) :=
      ComplexPoint.secondCountableTopology (X := Bl[X.over, I])
    have hdual := algebraicLineBundleComplexFirstChern_dual_of_iso
      (Bl[X.over, I]) d L L (Iso.refl L.obj)
    have heq := masterExceptionalDivisorClass_eq X.over I g
    have hdual' : algebraicLineBundleComplexFirstChern Bl[X.over, I] L.dual =
        -algebraicLineBundleComplexFirstChern Bl[X.over, I] L := hdual
    change DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (masterExceptionalDivisorClass X.over I g) =
      DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Bl[X.over, I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern Bl[X.over, I] L)
    rw [heq, hdual']
    simp
  let D : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
  have hc : ∀ x, Commute x D := ordinaryCohomologyRing_commute_of_even Ft
    (show Even 2 from ⟨1,rfl⟩) (masterExceptionalDivisorClass X.over I g)
  refine ⟨⟨D, Subalgebra.mem_center_iff.mpr fun x => (hc x).eq⟩, rfl, hD, ?_⟩
  intro k
  have ht : LaurentPolynomial.T 1 ∈ Subalgebra.center ℂ R := by
    rw [Subalgebra.mem_center_iff]
    intro x
    exact (LaurentPolynomial.commute_T _ _).eq.symm
  refine ⟨⟨LaurentPolynomial.C D - (k.val : R) * LaurentPolynomial.T 1,
    sub_mem (laurentPolynomial_C_mem_center _ hc)
      (mul_mem (Subalgebra.natCast_mem _ _) ht)⟩, ?_, rfl⟩
  have hz := (fixedDivisorBorelLaurentEvaluation_spec Ft).2.2 1
  rw [Nat.cast_one, pow_one] at hz
  change masterNormalFactorXt X.over I g k.val = localizedLambda Ft -
    fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.C D - (k.val : R) * LaurentPolynomial.T 1)
  rw [embedOrdinaryToLocalized_spec.2.2 X.over I g k.val, map_sub, map_mul, map_natCast,
    hz.trans (localizedZ_def Ft).symm, (fixedDivisorBorelLaurentEvaluation_spec Ft).1 D,
    Int.cast_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  change -embedOrdinaryToLocalized Ft D + localizedLambda Ft + _ = _
  abel

open scoped Classical in
/-- The blowup transform before restoring the string exponential. -/
theorem blowupDivisorTransform_solution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let sx : Λ := (0, ![1, 0, -1])
    let st : Λ := (0, ![0, 0, 1])
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    let restriction := masterBorelRestrictionHom X.over I g
    let E : OrdinaryModeRing Ft := LaurentPolynomial.C
      (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))
    ∀ f : D → M → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ,
      MasterEquivariantJFunction X I g frame f →
      (∀ d m, MasterBorelTangentCoefficient X I g d (f d m)) →
      ∀ (p : D → M → Polynomial (OrdinaryModeRing Ft))
          (a : D → M → ℕ+ →₀ OrdinaryModeRing Ft) (vt : Λ → M → OrdinaryModeRing Ft),
        (∀ d m, FixedDivisorBorelPartialFractionPresentation Ft
          (fun j => masterNormalFactorXt X.over I g j.val) (restriction (f d m)).2.2 (p d m) (a d m)) →
        (∀ d m (n : ℤ), vt (coord d + n • st) m = (divisorTransform E
          (divisorTransformPartialFractionExpansion E (p d m) (a d m))).coeff (-n)) →
        (∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • st = l) → ∀ m, vt l m = 0) →
        (∀ l, l ∉ lat.2.1.2.2 → ∀ m, vt l m = 0) →
        let bulk (a : Fin N ×ₗ ℕ) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
        let Xt := smoothCenterBlowupVariety X I r hr codimension
        ∃ Q : FourierChartFactors Ft Λ (Fin N ×ₗ ℕ) lat.2.1.2.2 lat.1.2.2.2 bulk,
          Q.primary 0 0 = 0 ∧ Q.regular 0 0 = 1 ∧ Q.primary st 0 = 0 ∧
          OrdinaryFourierSolutionValue Xt bulk
            (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
            Q.primary Q.regular (fun l m z => (vt l m).coeff z) := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro D M Λ lat coord sx st FX Ft
  let : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  let : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  let : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  let : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  intro restriction E f hf _ p a vt hp hm hoff hsupp
  classical
  let W := masterEquivariantTarget X I
  let _ : ModObj (T).X W.over := g.action
  let _ : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let aw : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let cw : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    smoothOfRelativeDimension_dim X
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap :=
    smoothOfRelativeDimension_dim X
  haveI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim X
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.over.hom :=
    smoothOfRelativeDimension_dim Xt
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left) Xt.structureMap :=
    smoothOfRelativeDimension_dim Xt
  haveI : IsProper (Xt.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Xt.over.hom)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Xt.over.left)
      (Xt.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim Xt
  haveI : SecondCountableTopology (ComplexPoint Xt.over) := ComplexPoint.secondCountableTopology Xt.over
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety W
  obtain ⟨hX, hZ, hXt, hall⟩ := fixedLocusTwistedRestriction.2 X I r hr codimension g
  let Z := (masterCenterNormalData X I r hr codimension).1
  have iZ := ((isTorusFixedComponent_iff W Z _).mp hZ.1).1
  have iXt := ((isTorusFixedComponent_iff W (smoothCenterBlowupVariety X I r hr codimension) _).mp
    hXt.1).1
  haveI hiX : IsClosedImmersion g.infinityComponent.left :=
    ((isTorusFixedComponent_iff W X _).mp hX.1).1
  let bulk (b : Fin N ×ₗ ℕ) : ℤ := 2 - (frame.degree b.1 : ℤ) - 2 * (b.2 : ℤ)
  obtain ⟨j⟩ := masterEquivariantFrame_index_nonempty X I g frame
  letI : Nonempty (Fin N ×ₗ ℕ) := ⟨toLex (j, 0)⟩
  have hposfin : ∀ n : ℕ, {b : Fin N ×ₗ ℕ | (ofLex b).2 ≤ n}.Finite := fun n => by
    refine ((Set.finite_univ (α := Fin N)).prod (Set.finite_Iic n)).preimage
      (f := fun b : Fin N ×ₗ ℕ => ofLex b) ofLex.injective.injOn |>.subset fun b hb => ?_
    exact ⟨Set.mem_univ _, hb⟩
  obtain ⟨hf0, hodd, hmem⟩ := masterJ_line_data X I g frame f hf
  let cc : D →+ Λ := (AddMonoidHom.ofClass lat.1.2.1).comp
    ((AddMonoidHom.ofClass (masterBlowupCurveEquiv X.over I)).comp (AddSubmonoid.subtype D))
  obtain ⟨hcd, hinj⟩ := master_curve_coordinate_mem_and_injective X I r hr codimension g
  have hfib : ∀ l, {d | cc d = l}.Finite := fun _ =>
    Set.Subsingleton.finite (fun _ h _ h' => hinj (Eq.trans h (Eq.symm h')))
  have hcoord0 : ∀ d, cc d = 0 → d = 0 := fun d h => hinj (h.trans (map_zero cc).symm)
  let channel : Λ →+ ℤ :=
    ({toFun := fun l => l.2 2, map_zero' := rfl, map_add' := fun _ _ => rfl} : Λ →+ ℤ)
  have hflat : ∀ l ∈ lat.2.1.1, channel l = 0 := by
    rintro _ ⟨δ, -, rfl⟩
    rfl
  have hst : lat.1.2.2.2 st = 2 := by
    rw [equivariantCurveLattice_degree_apply X.over I r hr codimension _ g
      (TopologicalSpace.dim X.over.left) 0 ![0, 0, 1]]
    norm_num
  have hi : ∀ (t : ℂˣ) (x : Ft), Point.continuousMap g.special (t • x) =
      t • Point.continuousMap g.special x :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  let line := g.ordinaryCartier.toInvertibleSheaf
  let V : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme :=
    fun _ => (InvertibleSheaf.toFiniteLocallyFree Xt.scheme).obj line
  obtain ⟨ρ, hrE, hrL, hd⟩ := blowupLine_den X I r hr codimension g
  obtain ⟨hEuler, hclass, hrd⟩ := blowupLineNormal_data Xt line
  obtain ⟨rk, bound, hb, hrk, htop, hbound⟩ :=
    @fixedLine_integral_rank X I _ _ r hr codimension g Xt _ _ g.special iXt
  obtain ⟨push, hpush, hp0, hpfin, hEx⟩ := @blowupLine_push X I _ _ r hr codimension g iXt
  obtain ⟨_, _, _, hC, hev⟩ := blowupExponentFacts X I r hr codimension g
  have hw := exponentWeightBlowup X I r hr codimension g
  have hE : LaurentPolynomial.C ρ.val = E := congrArg LaurentPolynomial.C hrE
  choose series he hpf using fun d m =>
    lineSignedExpansion Ft false E _ _ _ _ (hp d m) (by rw [← hE]; exact hd)
  let rd := degreeOnNumericalQuotient Xt.over.hom (V ⟨1, Finset.mem_singleton_self 1⟩).det
  have ht (d : effectiveNumericalCurveClasses Xt.structureMap) :
      (masterFourierNovikovExponents X I r hr codimension g).2.1 d =
        push d.val - rd d.val • st := by
    exact (hEx d).trans (congrArg (fun n : ℤ => push d.val - n • st) (hrd d).symm)
  have hdeg (d : effectiveNumericalCurveClasses Xt.structureMap) :
      lat.1.2.2.2 (push d.val) - 2 * rd d.val = 2 *
        numericalTangentFirstChernDegree (k := ℂ) (X := Xt.over.left)
          (TopologicalSpace.dim Xt.over.left) d := by
    have h := hw d
    rw [ht, map_sub, map_zsmul, hst, smul_eq_mul, mul_comm (rd d.val)] at h
    exact h
  rw [funext ht]
  have H := @lineDivisorTransform_solution Xt W aw cw _ _ _ _ _ _ g.special iXt Λ (Fin N ×ₗ ℕ) _ _ _ A hA (fun b : Fin N ×ₗ ℕ =>
    (ofLex b).2) hposfin lat.2.1.1 rk hrk htop cc hcd hcoord0 hfib lat.1.2.2.2 hev bulk hinj
    1 (Or.inr rfl) (by decide) line V (fun _ => ⟨Iso.refl _⟩) ρ ?_ ?_ push hpush hp0 hpfin st hst channel
    rfl hflat lat.2.1.2.2 bound hb (toLex (j, 0)) ?_
    f hf0 hodd ?_ (@hall hiX iZ iXt A hA N frame (fun b => (ofLex b).2) hposfin f hf).2.2 series
    p a ?_ vt ?_ hoff hsupp hi ?_ hdeg ?_ ?_
  rotate_left
  · erw [hrL, Int.cast_one, one_mul]
    exact hEuler
  · erw [hrL]
    exact hclass.symm
  · change 2 - (frame.degree j : ℤ) - 2 * (0 : ℤ) ≤ bound
    omega
  · intro d m
    have hd := hmem d m
    rw [masterEffectiveOrdinaryCoordinate_degree X I r hr codimension g d,
      masterEffectiveOrdinaryCoordinate_val X I r hr codimension g d] at hd
    exact hd
  · erw [hE]
    simp only [Int.cast_one]
    exact hpf
  · erw [hE]
    exact hm
  · intro d m
    have hd := he d m
    dsimp only [restriction] at hd
    rw [masterBorelRestrictionHom_apply X.over I g (f d m)] at hd
    exact hd
  · intro d
    exact (ht d) ▸ hC d
  · intro d
    have h := hbound d
    rw [hpush d] at h
    exact le_trans (hdeg d).le h
  · exact H

end HodgeAtoms
