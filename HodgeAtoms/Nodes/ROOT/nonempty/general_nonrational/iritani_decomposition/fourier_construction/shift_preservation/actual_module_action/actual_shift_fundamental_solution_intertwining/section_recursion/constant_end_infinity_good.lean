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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_variety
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
import HodgeAtoms.Nodes.«def».iritani.master_fixed_components_disjoint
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

theorem seidelGysinInfinity_pullback_eq_zero_of_component (k : ℤ) (j : Fin 3) (c₁ c₂ : ℤ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
    letI := loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
    ∀ (fI : (W[X, I]).over ⟶ E.variety.over),
      (∀ y : ComplexPoint (W[X, I]).over,
        Point.map fI y = E.points (seidelFibreInfinity k F[X, I] y)) →
      (∀ (τ : Bool → ℂˣ) (y : SeidelSpace k F[X, I]), τ • E.points y = E.points (τ • y)) →
      IsClosedImmersion fI.left →
      ∀ b ∈ masterComponentSupport X I g j, ∀ (ℓ : Fin 3), ℓ ≠ j →
      ∀ (M : TopCat.{0}),
        letI : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
        letI : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
        ∀ (e : C(M, ComplexPoint E.variety.over)) (he : ∀ (t : ℂˣ) (u : M), e (t • u) = t • e u) (_ : M),
          (∀ u, ∃ p : ComplexPoint Fc[g, ℓ].1, Point.map (Fc[g, ℓ].2 ≫ fI) p = e u) →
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
  intro fI hfI hact hfIclosed b hb ℓ hℓj M e he u₀ hall
  let : MulAction ℂˣ (ComplexPoint E.variety.over) :=
    loopCocharacterAction c₁ c₂ (ComplexPoint E.variety.over)
  let : ContinuousSMul ℂˣ (ComplexPoint E.variety.over) :=
    loopCocharacterAction_continuousSMul c₁ c₂ (ComplexPoint E.variety.over)
  let : MulAction ℂˣ M := Action.instMulAction (Action.trivial (V := Type) ℂˣ M)
  let : ContinuousSMul ℂˣ M := trivialTorusAction_continuousSMul M
  have : IsClosedImmersion fI.left := hfIclosed
  obtain ⟨p₀, -⟩ := hall u₀
  obtain ⟨Fℓ, eℓ, hw', hpb⟩ := masterComponentSupport_restrict_eq_zero X I g j ℓ hℓj p₀ b hb
  let : MulAction ℂˣ (ComplexPoint Fℓ.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Fℓ.over))
  let : ContinuousSMul ℂˣ (ComplexPoint Fℓ.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint Fℓ.over)
  have hpts : ∀ x : ComplexPoint Fℓ.over, Point.map ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) x =
      E.points (seidelFibreInfinity k F[X, I]
        (Point.map (Y := (W[X, I]).over) (eℓ.hom ≫ Fc[g, ℓ].2) x)) := fun x =>
          (Point.map_comp_apply _ _ x).trans (hfI _)
  have hi' : ∀ (t : ℂˣ) (x : ComplexPoint Fℓ.over),
      Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) (t • x) =
        t • Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) x := by
    intro t x
    have hx : seidelFibreCharacter k (loopCocharacter c₁ c₂ t) •
        Point.map (Y := (W[X, I]).over) (eℓ.hom ≫ Fc[g, ℓ].2) x =
          Point.map (Y := (W[X, I]).over) (eℓ.hom ≫ Fc[g, ℓ].2) x := (hw' _ x).symm
    have h1 : E.points (seidelFibreInfinity k F[X, I]
          (Point.map (Y := (W[X, I]).over) (eℓ.hom ≫ Fc[g, ℓ].2) x)) =
        loopCocharacter c₁ c₂ t • E.points (seidelFibreInfinity k F[X, I]
          (Point.map (Y := (W[X, I]).over) (eℓ.hom ≫ Fc[g, ℓ].2) x)) := by
      rw [hact, ← seidelFibreInfinity_equivariant, hx]
    exact (hpts x).trans (h1.trans
      (congrArg (fun z => loopCocharacter c₁ c₂ t • z) (hpts x).symm))
  have hform0 := seidelGysinInfinity_restrict_fixed X I g k ℓ c₁ c₂ Fℓ eℓ
    ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) hpts hi' hw' b
  rw [hpb] at hform0
  simp only [map_zero, Polynomial.zero_comp, mul_zero] at hform0
  have hpi : borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI)) hi'
      (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
        (E.classes (seidelGysinInfinity k F[X, I]
          (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) = 0 :=
    (borelTrivialActionPolynomialEquiv (ComplexPoint Fℓ.over) (fun _ _ => rfl)).symm.injective
      (hform0.trans (map_zero _).symm)
  have hall' : ∀ u, ∃ q : ComplexPoint Fℓ.over,
      Point.map ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) q = e u := by
    intro u
    obtain ⟨p, hp⟩ := hall u
    refine ⟨Point.map eℓ.inv p, Eq.trans ?_ hp⟩
    have hinv : Point.map eℓ.hom (Point.map eℓ.inv p) = p := by
      rw [← Point.map_comp_apply, Iso.inv_hom_id]
      exact CategoryTheory.Category.comp_id p
    exact congrArg (fun q => Point.map fI (Point.map (Y := (W[X, I]).over) Fc[g, ℓ].2 q)) hinv
  choose sf2 hsf2 using hall'
  have hFℓ : (![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) ℓ ≠ .whole := by
    fin_cases ℓ <;> simp
  have hcℓ : IsClosedImmersion (Fc[g, ℓ].2).left :=
    (seidelMasterComponent_properties g _ hFℓ).1
  have : IsClosedImmersion ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI).left := by
    change IsClosedImmersion ((eℓ.hom.left ≫ Fc[g, ℓ].2.left) ≫ fI.left)
    have : IsIso eℓ.hom.left := inferInstanceAs (IsIso ((Over.forget S).map eℓ.hom))
    have hcomp := (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.IsClosedImmersion
      eℓ.hom.left (Fc[g, ℓ].2).left).mpr hcℓ
    exact @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ _ _ hcomp hfIclosed
  have hscont2 : Continuous sf2 := by
    have hemb : Topology.IsEmbedding
        (Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) :
          ComplexPoint Fℓ.over → ComplexPoint E.variety.over) :=
      AlgebraicGeometry.ComplexPoint.isEmbedding_map_of_closedImmersion _
    have hcont : Continuous (fun u => Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) (sf2 u)) := by
      have hfun : (fun u => Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) (sf2 u)) = e := by
        funext u
        exact hsf2 u
      rw [hfun]
      exact e.continuous
    exact (hemb.isInducing.continuous_iff (f := sf2)).mpr hcont
  set s2 : C(M, ComplexPoint Fℓ.over) := ⟨sf2, hscont2⟩ with hs2def
  have hs2eq : ∀ (t : ℂˣ) (u : M), s2 (t • u) = t • s2 u := fun t u => rfl
  have he2comp : ∀ (t : ℂˣ) (u : M),
      ((Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI)).comp s2) (t • u) =
        t • ((Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI)).comp s2) u := by
    intro t u
    change Point.map ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) (sf2 u) =
      t • Point.map ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI) (sf2 u)
    rw [hsf2 u]
    exact he t u
  have hgen2 : ∀ (f : C(M, ComplexPoint E.variety.over))
      (hf : ∀ (t : ℂˣ) (u : M), f (t • u) = t • f u),
      f = (Point.continuousMap ((eℓ.hom ≫ Fc[g, ℓ].2) ≫ fI)).comp s2 →
      borelCohomologyRingPullback (R := ℂ) f hf
        (torusBorelOneParameterRestriction c₁ c₂ (ComplexPoint E.variety.over)
          (E.classes (seidelGysinInfinity k F[X, I]
            (seidelTransport k F[X, I] (seidelFibrePullback 0 F[X, I] b))))) = 0 := by
    intro f hf hfeq
    subst hfeq
    rw [borelCohomologyRingPullback_comp _ hi' s2 hs2eq he2comp, hpi, map_zero]
  exact hgen2 e he (ContinuousMap.ext (fun u => (hsf2 u).symm))

end HodgeAtoms
