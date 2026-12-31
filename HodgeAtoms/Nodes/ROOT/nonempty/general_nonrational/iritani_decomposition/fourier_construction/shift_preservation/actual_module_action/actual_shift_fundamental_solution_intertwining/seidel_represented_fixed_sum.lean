module

import TauCeti.Geometry.Manifold.Instances.Quotient
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelOrderedPairLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelOrderedBulkShuffle
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.ordered.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.structural_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_native_integral
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "LocH(" V ")" => (HomogeneousParameterLocalization ℂ) ⊗[ℚ] OrdinaryCohomologyRing (An(V)) ℚ

local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ


/-- For either unit weight k, any ordinary master coordinate d with represented section class d minus the cocharacter of weight minus k, and homogeneous constant insertions, the section coefficient is the signed sum of the three native fixed-component integrals of the fundamental solution coefficients. The second coefficient is flipped and translated by k. -/
@[blueprint "HodgeAtoms.seidelRepresentedFixedSum"]
theorem seidelRepresentedFixedSum
    (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    let coord (e : D[X, I]) : MasterCurveCoordinate N₁[X.over] :=
      (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let δ (j : Fin 3) : MasterCurveCoordinate N₁[X.over] :=
      MasterCurveCoordinate.mk 0 0 0 (-k) + masterSectionClass (label j) k
    let exp (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let Xf := seidelNormalFactorXUnit X.over I r hr hcodim g
    let Zn := seidelNormalFactorZNegUnit X.over I r hr hcodim g
    let Zp := seidelNormalFactorZPosUnit X.over I r hr hcodim g
    let Tf := seidelNormalFactorXtUnit X.over I r hr hcodim g
    let res := masterBorelRestrictionHom X.over I g
    let J (n : ℕ) (x y : L[X, I]) : Fin 3 → A :=
      ![masterComponentIntegralX X
          ((localizedBorelLoopParity (ComplexPoint X.over))^[n] (res x).1 * (if k = -1 then ((Xf 0 * Xf (-1))⁻¹).val.val else 1) *
            localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint X.over) (res y).1)),
        masterComponentIntegralZ X I
          ((localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))^[n] (res x).2.1 * (if k = -1 then ((Zn 0 * Zn (-1))⁻¹).val.val else ((Zp 0 * Zp (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Zc[X.over, I]) (res y).2.1)),
        masterComponentIntegralXt X I
          ((localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))^[n] (res x).2.2 * (if k = -1 then 1 else ((Tf 0 * Tf (-1))⁻¹).val.val) *
            localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint Blc[X.over, I]) (res y).2.2))]
    let KM (p : loop[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) :=
      equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
        degree bulk hbulk q (exp m) (borelLoopToRational F[X, I] p)
    let coordinates := masterCurveCoordinates X.over I r hr hcodim g
    let β : EquivariantNumericalCurveGroup (W[X, I]).over :=
      masterCocharacterClass X I r hr hcodim g (-k)
    let ordinary (e : MasterCurveCoordinate N₁[X.over]) : EquivariantNumericalCurveGroup (W[X, I]).over :=
      coordinates.symm e
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    ∀ (a b : BorelCohomologyRing F[X, I] ℂ) (na nb : ℕ),
      (∀ j, j ≠ na → a j = 0) → (∀ j, j ≠ nb → b j = 0) →
      ∀ (q : MasterCurveCoordinate N₁[X.over]) (mb : BulkMonomial[degree]), q.cocharacter = 0 →
      let p := Polynomial.C a
      let p' := Polynomial.C b
      let sec := -β + ordinary q
      let val := algebraMap P A
        (seidelSectionCoefficient E bulk (fun a => decide (degree a % 2 = 1)) sec
          (exp mb) (seidelFibreFromLoop 0 F[X, I] p)
          (seidelTransport k F[X, I]
            (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] p'))))
      let total : A :=
        ∑ j, ∑ᶠ t : (BulkMonomial[degree] × BulkMonomial[degree]) × (D[X, I] × D[X, I]),
          if exp t.1.1 + exp t.1.2 = exp mb ∧ coord t.2.1 + coord t.2.2 = q - δ j then
            (bulkKoszulSign (fun i => (degree i : ℤ))
              ((exp t.1.1).toMultiset.sort (· ≤ ·) ++
                (exp t.1.2).toMultiset.sort (· ≤ ·)).get : A) *
            J t.1.2.2.card (KM p t.2.1 t.1.1) (KM p' t.2.2 t.1.2) j
          else 0
      (∃ ε, E.IsSectionClass ε sec) → val = total := by
  classical
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  refine fun a b na nb ha hb q mb hq hsec => ?_
  have ends := seidelPairingLocalizationFormulaEnds X I g
  refine ends.elim fun act h => ?_
  refine h.elim fun cont h => ?_
  refine h.elim fun compat h => ?_
  refine h.elim fun fixed h => ?_
  refine h.elim fun dim h => ?_
  refine h.elim fun smooth h => ?_
  refine h.elim fun haus h => ?_
  refine h.elim fun compact h => ?_
  refine h.elim fun betti _ => ?_
  have manifolds :
      let F (j : Fin 3) := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] j)).1
      letI := smooth
      letI := haus
      letI : ∀ j, ChartedSpace (Fin (dim j) → ℂ) (An(F j)) := fun j =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap (F j) (𝟙 (Space(F j)))).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id (F j))).chartedSpace
      ∀ j, IsManifold 𝓘(ℂ, Fin (dim j) → ℂ) ω (An(F j)) := by
    dsimp only
    intro j
    let V := (seidelMasterComponent g (![MasterFixedComponent.X, .Z, .Xt] j)).1
    let _ : SmoothOfRelativeDimension (dim j) V.hom := smooth j
    let f := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
    exact f.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
      (I := 𝓘(ℂ, Fin (dim j) → ℂ)) (n := ω) f.surjective.hasRightInverse.choose_spec
      (fun _ _ he => ⟨id, contMDiffAt_id, f.injective he, Filter.EventuallyEq.rfl⟩)
  obtain ⟨e, s, hs⟩ := seidelPairingLocalizationFormulaEulerSpec X I r hr hcodim g k hk
  obtain ⟨values, images, words⟩ := seidelOrderedPairLocalization X I r hr hcodim g degree bulk hbulk k hk
    act cont compat fixed dim smooth haus compact betti manifolds e s hs a b na nb ha hb mb q hq hsec
  have shuffle := seidelOrderedBulkShuffle X I r hr hcodim g degree k hk
    act cont compat fixed dim smooth haus compact betti manifolds s mb q values
  have integrate := seidelNativeComponentIntegral X I r hr hcodim g k hk
    act cont compat fixed dim smooth haus compact betti manifolds e s hs
  refine Eq.trans ?_ (shuffle.trans ?_)
  · let ordinary : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm q
    exact seidelSectionCoefficient_ordered (seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g))
      bulk (fun a => decide (degree a % 2 = 1))
      (-masterCocharacterClass X I r hr hcodim g (-k) + ordinary)
      (bulkIndexExponent (d := degree) mb) (seidelFibreFromLoop 0 F[X, I] (Polynomial.C a))
      (seidelTransport k F[X, I]
        (seidelFibreFromLoop 0 F[X, I] (borelLoopNegateZ F[X, I] (Polynomial.C b)))) _ words
  refine Finset.sum_congr rfl fun j _ => finsum_congr fun t => ?_
  refine if_congr Iff.rfl ?_ rfl
  let coeff (x : BorelCohomologyRing F[X, I] ℂ) (q' : D[X, I]) (m : BulkMonomial[degree]) :=
    equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
      degree bulk hbulk q' (bulkIndexExponent (d := degree) m)
      (borelLoopToRational F[X, I] (Polynomial.C x))
  let classes (j : Fin 3) (side : Bool) (m : BulkMonomial[degree]) (d : D[X, I]) :=
    descendantBulkCoefficient (fun i => decide (degree i % 2 = 1))
      (bulkIndexExponent (d := degree) m) (values j side d)
  have hi := integrate (fun l => classes l false t.1.1 t.2.1)
    (fun l => classes l true t.1.2 t.2.2)
    (coeff a t.2.1 t.1.1) (coeff b t.2.2 t.1.2)
    (images t.1.1 t.2.1).1 (images t.1.2 t.2.2).2 t.1.2.2.card j
  exact congrArg (fun z : A => (bulkKoszulSign (fun i => (degree i : ℤ))
    (((bulkIndexExponent (d := degree) t.1.1).toMultiset.sort (· ≤ ·) ++
      (bulkIndexExponent (d := degree) t.1.2).toMultiset.sort (· ≤ ·)).get) : A) * z) hi

end HodgeAtoms
