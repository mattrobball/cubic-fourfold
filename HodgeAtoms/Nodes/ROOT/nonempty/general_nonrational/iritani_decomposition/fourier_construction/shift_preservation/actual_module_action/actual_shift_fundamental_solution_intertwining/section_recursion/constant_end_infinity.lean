module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.unit_pullback_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_infinity_classify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_restrict_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_infinity_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_infinity_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelDisjointFibreMaps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pullback_two_step
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Projective

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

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
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction

/-- A class pushed forward from the fibre at infinity and supported on one fixed component restricts
to zero on every family of fixed points that is not separated by closed subschemes and is not over
that component at infinity. -/
@[blueprint "HodgeAtoms.seidelGysinInfinity_pullback_eq_zero"]
theorem seidelGysinInfinity_pullback_eq_zero (k : ℤ) (j : Fin 3) (c₁ c₂ : ℤ) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (h₃ : c₁ - k * c₂ ≠ 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
    ∀ b ∈ masterComponentSupport X I g j,
    ∀ (M : TopCat.{0}),
      letI : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
      letI : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
      ∀ (e : C(M, ComplexPoint E.variety.over)) (he : ∀ (t : ℂˣ) (u : M), e (t • u) = t • e u)
        (u₀ : M),
        (∀ (F₁ F₂ : Over S) (i₁ : F₁ ⟶ E.variety.over) (i₂ : F₂ ⟶ E.variety.over)
            [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
            (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
            (∀ u, (∃ q, Point.map i₁ q = e u) ∨ ∃ q, Point.map i₂ q = e u) →
            (∀ u, ∃ q, Point.map i₁ q = e u) ∨ ∀ u, ∃ q, Point.map i₂ q = e u) →
        (∀ x : ComplexPoint Fc[g, j].1,
          e u₀ ≠ E.points (seidelFibreInfinity k F[X, I] (x ≫ Fc[g, j].2))) →
        borelCohomologyRingPullback (R := ℂ) e he
          (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
            (E.classes (seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) = 0 := by
  let : ModObj (T₁).X (W[X, I]).over := masterTargetModObj g
  let : MulAction ℂˣ F[X, I] := masterTargetMulAction g
  let : ContinuousSMul ℂˣ F[X, I] := masterTarget_continuousSMul g
  intro E
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  intro b hb M e he u₀ hsep hu
  letI : MulAction ℂˣ (ComplexPoint E.variety.over) :=
    loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
  letI : ContinuousSMul ℂˣ (ComplexPoint E.variety.over) :=
    loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
  letI : ContinuousSMul (Bool → ℂˣ) (SeidelSpace k F[X, I]) :=
    seidelSpaceAction_continuousSMul k F[X, I]
  letI : MulAction ℂˣ (SeidelSpace k F[X, I]) := loopCocharacterAction c₁ c₂ (SeidelSpace k F[X, I])
  letI : ContinuousSMul ℂˣ (SeidelSpace k F[X, I]) :=
    loopCocharacterAction_continuousSMul c₁ c₂ (SeidelSpace k F[X, I])
  letI : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
  letI : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
  obtain ⟨f₀, fI, hf₀, hfI, hinj0, hinjI, hdisj⟩ := seidelDisjointFibreMaps E
  haveI : IsClosedImmersion f₀.left :=
    seidelFibreInclusion_isClosedImmersion E seidelZeroVector f₀ (fun y => by
      rw [hf₀ y, seidelFibreZero_apply])
  haveI : IsClosedImmersion fI.left :=
    seidelFibreInclusion_isClosedImmersion E seidelInfinityVector fI (fun y => by
      rw [hfI y, seidelFibreInfinity_apply])
  have hact : ∀ (τ : Bool → ℂˣ) (y : SeidelSpace k F[X, I]),
      τ • E.points y = E.points (τ • y) :=
    fun τ y => congrArg (fun y => E.points (τ • y)) (E.points.symm_apply_apply y)
  have hfixe : ∀ (u : M) (t : ℂˣ), t • e u = e u := by
    intro u t
    have h := he t u
    change e u = t • e u at h
    exact h.symm
  have hmaster : ∀ (w : F[X, I]) (c : ℤ), c ≠ 0 → (∀ t : ℂˣ, (t ^ c) • w = w) →
      ∀ t : ℂˣ, t • w = w := by
    intro w c hc hwfix t
    haveI : RootableBy ℂˣ ℕ := rootableByOfPowLeftSurj ℂˣ ℕ fun {n} hn u => by
      obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Nat.pos_of_ne_zero hn)
      have hv₀ : v ≠ 0 := fun hz => u.ne_zero (by simpa [hz, hn] using hv.symm)
      exact ⟨Units.mk0 v hv₀, Units.ext hv⟩
    haveI : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
    obtain ⟨v, rfl⟩ := RootableBy.surjective_pow ℂˣ ℤ hc t
    exact hwfix v
  have hclass : ∀ u : M,
      (∃ w : F[X, I], e u = Point.map f₀ w ∧ ∀ t : ℂˣ, (t ^ c₁) • w = w) ∨
        ∃ w : F[X, I], e u = Point.map fI w ∧ ∀ t : ℂˣ, (t ^ (c₁ - k * c₂)) • w = w := by
    intro u
    have hfixy : ∀ t : ℂˣ, t • E.points.symm (e u) = E.points.symm (e u) := by
      intro t
      have h1 : (loopCocharacter c₁ c₂ t) • E.points.symm (e u) = E.points.symm (e u) := by
        apply E.points.injective
        rw [← hact, E.points.apply_symm_apply]
        exact hfixe u t
      exact h1
    rcases seidelLoopFixed_classification (Y := F[X, I]) c₁ c₂ h₁ h₂ h₃
        (E.points.symm (e u)) hfixy with ⟨w, hw, hwfix⟩ | ⟨w, hw, hwfix⟩
    · refine Or.inl ⟨w, ?_, hwfix⟩
      rw [hf₀ w, ← hw, E.points.apply_symm_apply]
    · refine Or.inr ⟨w, ?_, hwfix⟩
      rw [hfI w, ← hw, E.points.apply_symm_apply]
  have hdisj0 : ∀ q₁ q₂, Point.map f₀ q₁ ≠ Point.map fI q₂ := by
    intro q1 q2 hq
    rw [hf₀, hfI] at hq
    exact seidelFibreZero_ne_seidelFibreInfinity k F[X, I] q1 q2 (E.points.injective hq)
  have hA := hsep (W[X, I]).over (W[X, I]).over f₀ fI hdisj0 (fun u =>
    (hclass u).elim (fun ⟨w, hw, _⟩ => Or.inl ⟨w, hw.symm⟩)
      (fun ⟨w, hw, _⟩ => Or.inr ⟨w, hw.symm⟩))
  rcases hA with hall0 | hallI
  · exact seidelGysinInfinity_pullback_eq_zero_zero X I g k j c₁ c₂ h₁ h₂ h₃ b hb M e he (fun u =>
      (hall0 u).elim fun w hw => ⟨w, by rw [← hw, hf₀ w]⟩)
  · exact seidelGysinInfinity_pullback_eq_zero_infinity X I g k j c₁ c₂ h₁ h₂ h₃ b hb M e he u₀ hsep hu
      (fun u => (hallI u).elim fun w hw => ⟨w, by rw [← hw, hfI w]⟩)

end HodgeAtoms
