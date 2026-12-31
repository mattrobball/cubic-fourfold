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

theorem seidelGysinInfinity_pullback_eq_zero_zero (k : ℤ) (j : Fin 3) (c₁ c₂ : ℤ) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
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
      ∀ (e : C(M, ComplexPoint E.variety.over)) (he : ∀ (t : ℂˣ) (u : M), e (t • u) = t • e u),
        (∀ u : M, ∃ w : F[X, I], e u = E.points (seidelFibreZero k F[X, I] w)) →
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
  intro b hb M e he hall0pt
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
  have hall0 : ∀ u, ∃ q, Point.map f₀ q = e u := fun u =>
    (hall0pt u).elim fun w hw => ⟨w, by rw [hf₀ w, ← hw]⟩
  have hclass0 : ∀ u : M, ∃ w : F[X, I], e u = Point.map f₀ w ∧
      ∀ t : ℂˣ, (t ^ c₁) • w = w := by
    intro u
    rcases hclass u with ⟨w, hw, hwfix⟩ | ⟨w, hw, hwfix⟩
    · exact ⟨w, hw, hwfix⟩
    · exfalso
      obtain ⟨w0, hw0⟩ := hall0pt u
      exact seidelFibreZero_ne_seidelFibreInfinity k F[X, I] w0 w
        (E.points.injective (hw0.symm.trans (hw.trans (hfI w))))
  choose sf hsf using hall0
  have hscont : Continuous sf := by
    have hemb : Topology.IsEmbedding
        (Point.continuousMap f₀ : F[X, I] → ComplexPoint E.variety.over) :=
      AlgebraicGeometry.ComplexPoint.isEmbedding_map_of_closedImmersion f₀
    have hcont : Continuous ((Point.continuousMap f₀) ∘ sf) := by
      have hfun : (Point.continuousMap f₀) ∘ sf = e := by
        funext u
        exact hsf u
      rw [hfun]
      exact e.continuous
    exact (hemb.isInducing.continuous_iff (f := sf)).mpr hcont
  set s : C(M, F[X, I]) := ⟨sf, hscont⟩ with hsdef
  have hsfix : ∀ (u : M) (t : ℂˣ), (t ^ c₁) • sf u = sf u := by
    intro u t
    obtain ⟨w, hw, hwfix⟩ := hclass0 u
    have hsw : sf u = w := hinj0 (by rw [hsf u, hw])
    rw [hsw]
    exact hwfix t
  letI : MulAction (Bool → ℂˣ) F[X, I] := seidelFibreAction 0 F[X, I]
  letI : ContinuousSMul (Bool → ℂˣ) F[X, I] := seidelFibreAction_continuousSMul 0 F[X, I]
  letI : ContinuousSMul (Bool → ℂˣ) (SeidelSpace k F[X, I]) :=
    seidelSpaceAction_continuousSMul k F[X, I]
  have hf₀eq : ∀ (t : ℂˣ) (w : F[X, I]),
      Point.continuousMap f₀
          (@SMul.smul ℂˣ F[X, I] (loopCocharacterAction c₁ c₂ F[X, I]).toSMul t w) =
        t • Point.continuousMap f₀ w := by
    intro t w
    letI instM : MulAction ℂˣ F[X, I] := masterTargetMulAction g
    show Point.map f₀ (seidelFibreCharacter 0 (loopCocharacter c₁ c₂ t) • w) =
      (loopCocharacter c₁ c₂ t) • Point.map f₀ w
    rw [hf₀, hf₀,
      @seidelFibreZero_equivariant k F[X, I] _ instM
        (loopCocharacter c₁ c₂ t) w, ← hact]
  have hvan0 : @borelCohomologyRingPullback F[X, I] (ComplexPoint E.variety.over) _
      (loopCocharacterAction c₁ c₂ F[X, I]) (loopCocharacterAction_continuousSMul c₁ c₂ F[X, I]) _
      (loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over))
      (loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over))
      ℂ _ (Point.continuousMap f₀) hf₀eq
      (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
        (E.classes (seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) = 0 := by
    letI : MulAction (Unit → ℂˣ) F[X, I] :=
      @unitTorusAction F[X, I] (loopCocharacterAction c₁ c₂ F[X, I])
    letI : ContinuousSMul (Unit → ℂˣ) F[X, I] :=
      ⟨@Continuous.smul ℂˣ F[X, I] _ _ _ _
        (loopCocharacterAction c₁ c₂ F[X, I]).toSMul
        (loopCocharacterAction_continuousSMul c₁ c₂ F[X, I]) _ _
        ((continuous_apply ()).comp continuous_fst) continuous_snd⟩
    letI : MulAction (Unit → ℂˣ) (ComplexPoint E.variety.over) :=
      @unitTorusAction _ (loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over))
    letI : ContinuousSMul (Unit → ℂˣ) (ComplexPoint E.variety.over) :=
      ⟨@Continuous.smul ℂˣ (ComplexPoint E.variety.over) _ _ _ _
        (loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)).toSMul
        (loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)) _ _
        ((continuous_apply ()).comp continuous_fst) continuous_snd⟩
    have key := @unitTorusBorelComparison_borelCohomologyRingPullback F[X, I]
      (ComplexPoint E.variety.over) _ (loopCocharacterAction c₁ c₂ F[X, I])
      (loopCocharacterAction_continuousSMul c₁ c₂ F[X, I]) _
      (loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over))
      (loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over))
      (Point.continuousMap f₀) hf₀eq
      (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
        (E.classes (seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)))))
    apply (@unitTorusBorelComparison_existsUnique F[X, I] _
      (loopCocharacterAction c₁ c₂ F[X, I])
      (loopCocharacterAction_continuousSMul c₁ c₂ F[X, I])).choose.injective
    rw [map_zero, key]
    have hξ : (unitTorusBorelComparison_existsUnique (ComplexPoint E.variety.over)).choose
          (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
            (E.classes (seidelGysinInfinity k F[X, I]
              (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) =
        torusBorelPullback ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
          ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ())) (ContinuousMap.id _)
          (fun _ _ => rfl) (E.classes (seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)))) := by
      have h1 := torusBorelOneParameterRestriction_apply c₁ c₂ (ComplexPoint E.variety.over)
        (E.classes (seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))
      calc (unitTorusBorelComparison_existsUnique _).choose
            (torusBorelOneParameterRestriction c₁ c₂ _ _) =
          (unitTorusBorelComparison_existsUnique _).choose
            ((unitTorusBorelComparison_existsUnique _).choose.symm.toAlgHom
              (torusBorelPullback ((loopCocharacter c₁ c₂).comp
                  (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
                ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
                (ContinuousMap.id _) (fun _ _ => rfl) (E.classes _))) := congrArg _ h1
        _ = torusBorelPullback ((loopCocharacter c₁ c₂).comp
              (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
            (ContinuousMap.id _) (fun _ _ => rfl) (E.classes _) :=
          AlgEquiv.apply_symm_apply _ _
    rw [hξ, SeidelVariety.classes_apply]
    have hstep1 := torusBorelPullback_pullback (MonoidHom.id (Unit → ℂˣ)) continuous_id
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (Point.continuousMap f₀) (fun t yy => hf₀eq (t ()) yy)
      (ContinuousMap.id _) (fun _ _ => rfl)
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (Point.continuousMap f₀) (fun t yy => hf₀eq (t ()) yy)
      (fun _ => rfl) (fun _ => rfl)
      (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
        ⟨E.points.symm, E.points.symm.continuous⟩
        (fun t x => E.points.symm_apply_apply (t • E.points.symm x))
        (seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))
    rw [hstep1]
    have hstep2 := torusBorelPullback_pullback
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (Point.continuousMap f₀) (fun t yy => hf₀eq (t ()) yy)
      ⟨E.points.symm, E.points.symm.continuous⟩
      (fun t x => E.points.symm_apply_apply (t • E.points.symm x))
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (seidelFibreZero k F[X, I])
      (fun t yy => by
        show seidelFibreZero k F[X, I]
            (@SMul.smul ℂˣ F[X, I] (loopCocharacterAction c₁ c₂ F[X, I]).toSMul (t ()) yy) =
          (loopCocharacter c₁ c₂ (t ())) • seidelFibreZero k F[X, I] yy
        exact seidelFibreZero_equivariant k F[X, I] (loopCocharacter c₁ c₂ (t ())) yy)
      (fun _ => rfl) (fun yy => by
        show E.points.symm (Point.map f₀ yy) = seidelFibreZero k F[X, I] yy
        rw [hf₀ yy, E.points.symm_apply_apply])
      (seidelGysinInfinity k F[X, I]
        (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)))
    rw [hstep2]
    have hstep3 := torusBorelPullback_pullback
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (MonoidHom.id (Bool → ℂˣ)) continuous_id
      (ContinuousMap.id _) (fun _ _ => rfl)
      (seidelFibreZero k F[X, I]) (seidelFibreZero_equivariant k F[X, I])
      ((loopCocharacter c₁ c₂).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous c₁ c₂).comp (continuous_apply ()))
      (seidelFibreZero k F[X, I])
      (fun t yy => by
        show seidelFibreZero k F[X, I]
            (@SMul.smul ℂˣ F[X, I] (loopCocharacterAction c₁ c₂ F[X, I]).toSMul (t ()) yy) =
          (loopCocharacter c₁ c₂ (t ())) • seidelFibreZero k F[X, I] yy
        exact seidelFibreZero_equivariant k F[X, I] (loopCocharacter c₁ c₂ (t ())) yy)
      (fun _ => rfl) (fun _ => rfl)
      (seidelGysinInfinity k F[X, I]
        (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b)))
    rw [← hstep3, ← seidelRestrictZero_eq, seidelGysinInfinity_restrictZero, map_zero]
  have hs_eq : ∀ (t : ℂˣ) (u : M), s (t • u) =
      @SMul.smul ℂˣ F[X, I] (loopCocharacterAction c₁ c₂ F[X, I]).toSMul t (s u) := by
    intro t u
    have hchar : seidelFibreCharacter 0 (loopCocharacter c₁ c₂ t) = t ^ c₁ := by
      have h := DFunLike.congr_fun (seidelFibreCharacter_zero_comp_loopCocharacter c₁ c₂) t
      simpa using h
    have hsmul : @SMul.smul ℂˣ F[X, I] (loopCocharacterAction c₁ c₂ F[X, I]).toSMul t (s u) =
        @SMul.smul ℂˣ F[X, I] (masterTargetMulAction g).toSMul (t ^ c₁) (s u) := by
      show @SMul.smul ℂˣ F[X, I] (masterTargetMulAction g).toSMul
          (seidelFibreCharacter 0 (loopCocharacter c₁ c₂ t)) (s u) =
        @SMul.smul ℂˣ F[X, I] (masterTargetMulAction g).toSMul (t ^ c₁) (s u)
      rw [hchar]
    have h1 : s (t • u) = sf u := rfl
    rw [h1, hsmul]
    exact (hsfix u t).symm
  have he_comp : ∀ (t : ℂˣ) (u : M),
      ((Point.continuousMap f₀).comp s) (t • u) = t • ((Point.continuousMap f₀).comp s) u := by
    intro t u
    change Point.map f₀ (sf u) = t • Point.map f₀ (sf u)
    rw [hsf u]
    exact he t u
  have hgen : ∀ (f : C(M, ComplexPoint E.variety.over))
      (hf : ∀ (t : ℂˣ) (u : M), f (t • u) = t • f u),
      f = (Point.continuousMap f₀).comp s →
      borelCohomologyRingPullback (R := ℂ) f hf
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
          (E.classes (seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) = 0 := by
    intro f hf hfeq
    subst hfeq
    letI : MulAction ℂˣ F[X, I] := loopCocharacterAction c₁ c₂ F[X, I]
    letI : ContinuousSMul ℂˣ F[X, I] := loopCocharacterAction_continuousSMul c₁ c₂ F[X, I]
    rw [borelCohomologyRingPullback_comp (Point.continuousMap f₀) hf₀eq s hs_eq he_comp,
      hvan0, map_zero]
  exact hgen e he (ContinuousMap.ext (fun u => (hsf u).symm))

end HodgeAtoms
