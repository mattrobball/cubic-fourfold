module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.rank_difference
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.construction.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.geometric_single.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.represented_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] Classical.propDecidable in
/-- For an algebraic action, geometrically marked Borel stages exist whose descendant coefficients
restrict to each other from every later stage. -/
@[blueprint "geometric_borel_compatible_stages_exist"]
theorem exists_compatible_geometricBorelStages (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) :
    ∃ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (_ : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (v i).support) a)) := by
  classical
  have build := fun s => exists_rankOne_geometricStage_of_ranks Y _action n s
    (fun c : representedStableMapNumericalFiber Y d => c.val.2)
    (fun c {_} => stableMapAbsolutePOT_rankDifference Y n c.val.2)
  choose stages mark using build
  refine ⟨stages, mark, representedBorelDescendantAssembly_compatible Y n d stages mark v a ?_⟩
  intro c s t q hst _ hk
  exact geometricStage_single_restrict Y _action n d c.val.2 a s t q hst hk

end HodgeAtoms
