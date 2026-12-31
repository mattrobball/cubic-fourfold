module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.one_parameter_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Rank-two equivariant invariants of the total space of a smooth morphism to a curve, in classes
of the fibre over a fixed point and with one insertion multiplied by the class of that point, are
the invariants of the fibre. -/
@[blueprint "HodgeAtoms.torusGromovWitten_smooth_fibre"]
theorem torusGromovWitten_smooth_fibre (E F C : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X E.over] [MulAction (Bool → ℂˣ) (ComplexPoint E.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint E.over)]
    [ModObj (T₂).X F.over] [MulAction (Bool → ℂˣ) (ComplexPoint F.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint F.over)]
    [ModObj (T₂).X C.over] [MulAction (Bool → ℂˣ) (ComplexPoint C.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint C.over)]
    (hE : IsLoopTorusAction E) (hF : IsLoopTorusAction F) (hC : IsLoopTorusAction C)
    (dim : TopologicalSpace.dim C.over.left = 1)
    (f : E.over ⟶ C.over) [Smooth f.left] (j : F.over ⟶ E.over) [IsClosedImmersion j.left]
    (o : ComplexPoint C.over) (cart : IsPullback j.left F.structureMap f.left o.left)
    (hloc : IsEtaleLocallyProduct f.left C.structureMap)
    (fc : C(ComplexPoint E.over, ComplexPoint C.over)) (hfc : ∀ x, fc x = Point.map f x)
    (hf : ∀ (t : Bool → ℂˣ) x, fc (t • x) = t • fc x)
    (jc : C(ComplexPoint F.over, ComplexPoint E.over)) (hjc : ∀ y, jc y = Point.map j y)
    (hj : ∀ (t : Bool → ℂˣ) y, jc (t • y) = t • jc y)
    (ho : ∀ t : Bool → ℂˣ, t • o = o)
    (w₀ : torusBorelCohomology Bool (ComplexPoint C.over))
    (hw : ∀ a b : ℤ,
      letI : ModObj (T₁).X C.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom C.over
      letI := loopCocharacterAction a b (ComplexPoint C.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint C.over)
      ∀ (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit o (t • x) =
          t • ContinuousMap.const PUnit o x)
        (y : BorelCohomologyRing (ComplexPoint C.over) ℂ) (q : Polynomial ℂ),
        borelCohomologyRingPullback (ContinuousMap.const PUnit o) ho y =
          Polynomial.aeval (borelLambda PUnit ℂ) q →
        IsGeometricBorelDescendantValue C 3 0
          ![torusBorelOneParameterRestriction a b (ComplexPoint C.over) w₀, y, 1] (fun _ => 0) q)
    (hinj : Function.Injective (numericalInclusionPushforward j.left (Over.w j)))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (α : torusBorelCohomology Bool (ComplexPoint E.over))
    (x : Fin n → torusBorelCohomology Bool (ComplexPoint E.over)) :
    torusGromovWitten E hE (n + 1) (numericalInclusionPushforward j.left (Over.w j) d)
      (Fin.cons (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id fc hf w₀ * α) x) =
    torusGromovWitten F hF (n + 1) d
      (Fin.cons (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id jc hj α)
        (fun i => torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id jc hj (x i))) := by
  classical
  have hp := (isTorusGromovWittenValue_iff _ _ _ _ _).mp
    (isTorusGromovWittenValue_torusGromovWitten E hE (n + 1)
      (numericalInclusionPushforward j.left (Over.w j) d)
      (Fin.cons (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id fc hf w₀ * α) x))
  symm
  refine torusGromovWitten_eq_of_value F hF _ _ _ _ ((isTorusGromovWittenValue_iff _ _ _ _ _).mpr ?_)
  intro a b
  have hp := hp a b
  have hw := hw a b
  have rE := isLoopTorusAction_restrict E hE a b
  have rF := isLoopTorusAction_restrict F hF a b
  have rC := isLoopTorusAction_restrict C hC a b
  have eE := fun z => torusBorelOneParameterRestriction_pullback a b _ _ fc hf z
  have eF := fun z => torusBorelOneParameterRestriction_pullback a b _ _ jc hj z
  let : ModObj (T₁).X E.over := Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom E.over
  let := loopCocharacterAction a b (ComplexPoint E.over)
  have := loopCocharacterAction_continuousSMul a b (ComplexPoint E.over)
  let : ModObj (T₁).X F.over := Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom F.over
  let := loopCocharacterAction a b (ComplexPoint F.over)
  have := loopCocharacterAction_continuousSMul a b (ComplexPoint F.over)
  let : ModObj (T₁).X C.over := Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom C.over
  let := loopCocharacterAction a b (ComplexPoint C.over)
  have := loopCocharacterAction_continuousSMul a b (ComplexPoint C.over)
  have ho' : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit o (t • x) =
      t • ContinuousMap.const PUnit o x := fun t _ => (ho (loopCocharacter a b t)).symm
  have e1 : (fun i => torusBorelOneParameterRestriction a b (ComplexPoint E.over)
      ((Fin.cons (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id fc hf w₀ * α) x :
        Fin (n + 1) → torusBorelCohomology Bool (ComplexPoint E.over)) i)) =
      Fin.cons (borelCohomologyRingPullback fc (fun t y => hf (loopCocharacter a b t) y)
          (torusBorelOneParameterRestriction a b _ w₀) *
          torusBorelOneParameterRestriction a b _ α)
        (fun i => torusBorelOneParameterRestriction a b _ (x i)) := by
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    exact (map_mul _ _ _).trans (congrArg (· * _) (eE w₀).symm)
  have e2 : (fun i => torusBorelOneParameterRestriction a b (ComplexPoint F.over)
      ((Fin.cons (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id jc hj α)
        (fun i => torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id jc hj (x i)) :
        Fin (n + 1) → torusBorelCohomology Bool (ComplexPoint F.over)) i)) =
      Fin.cons (borelCohomologyRingPullback jc (fun t y => hj (loopCocharacter a b t) y)
          (torusBorelOneParameterRestriction a b _ α))
        (fun i => borelCohomologyRingPullback jc (fun t y => hj (loopCocharacter a b t) y)
          (torusBorelOneParameterRestriction a b _ (x i))) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (eF α).symm
    · exact (eF (x i)).symm
  rw [e2]
  rw [e1] at hp
  exact borelValue_smooth_fibre E F C rE rF rC dim f j o cart hloc fc hfc
    (fun t y => hf (loopCocharacter a b t) y) jc hjc (fun t y => hj (loopCocharacter a b t) y) ho'
    _ (hw ho') hinj n d _ _ _ hp

end HodgeAtoms
