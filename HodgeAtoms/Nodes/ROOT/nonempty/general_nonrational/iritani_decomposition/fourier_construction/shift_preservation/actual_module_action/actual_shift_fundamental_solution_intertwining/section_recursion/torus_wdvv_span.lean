module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_lift
import HodgeAtoms.Nodes.def.iritani.graded_quotient_homogeneous_basis
import TauCeti.Algebra.Algebra.Tower
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_stage
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.def.iritani.borel_homogeneous_lifts
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_class
import HodgeAtoms.Nodes.def.iritani.borel_lefschetz_exists
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.def.iritani.borel_graded_lambda_exact
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_injective_low
import HodgeAtoms.Nodes.def.iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

/-- The image of the one-parameter restriction spans the rank-one equivariant cohomology over
the polynomials: homogeneous lifts of an ordinary basis in rank two restrict to lifts of the
same ordinary classes. -/
theorem torusBorelOneParameterRestriction_span (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (u v : ℤ) :
    letI : ModObj (T₁).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
    letI := loopCocharacterAction u v (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul u v (ComplexPoint V.over)
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint V.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint V.over) ℂ)).toRingHom
    Submodule.span (Polynomial ℂ)
      (Set.range (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) = ⊤ := by
  letI : ModObj (T₁).X V.over :=
    Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
  letI := loopCocharacterAction u v (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul u v (ComplexPoint V.over)
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint V.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint V.over) ℂ)).toRingHom
  show Submodule.span (Polynomial ℂ)
      (Set.range (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) = ⊤
  have hinj := borelLambda_injective_loopCocharacter V action u v
  let Z := ComplexPoint V.over
  let A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)
  let O := fun k : ℕ =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let ev := Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)
  let : Module (Polynomial ℂ) (DirectSum ℕ A) := Module.compHom _ ev.toRingHom
  let : IsScalarTower ℂ (Polynomial ℂ) (DirectSum ℕ A) :=
    AlgHom.isScalarTower_compHom (M := BorelCohomologyRing Z ℂ) ev
  obtain ⟨lam, hX, hk⟩ := borelGradedLambdaExact Z
  have hi : ∀ k, Function.Injective (lam k) := by
    intro k x y he
    have hm (v : A k) : borelLambda Z ℂ * DirectSum.of A k v =
        DirectSum.of A (k + 2) (lam k v) := by
      have h := hX k v
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) Polynomial.X * DirectSum.of A k v = _ at h
      rw [Polynomial.aeval_X] at h
      exact h
    apply DirectSum.of_injective (β := A) k
    apply hinj
    exact (hm x).trans ((congrArg (DirectSum.of A (k + 2)) he).trans (hm y).symm)
  obtain ⟨N,b,deg,_,_,_,hb⟩ := exists_homogeneousBasis_with_one V
  choose y hy using hb
  choose z hdeg hz using fun i => torusWDVV_lift V action (deg i) (y i)
  let c := fun i => torusBorelOneParameterRestriction u v Z (z i)
  have hc : ∀ i, ∃ (x : A (deg i)) (y : O (deg i)), c i = DirectSum.of A (deg i) x ∧
      b i = DirectSum.of O (deg i) y ∧ borelStageRes Z (deg i) (deg i) x = y := by
    intro i
    refine ⟨c i (deg i), y i, ?_, hy i, hz i u v⟩
    apply DFinsupp.ext
    intro j
    by_cases h : j = deg i
    · subst j; exact (DirectSum.of_eq_same (β := A) (deg i) (c i (deg i))).symm
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      exact not_ne_iff.mp fun e =>
        h (torusBorelOneParameterRestriction_mem_degree u v Z (deg i) (z i) (hdeg i) j e)
  obtain ⟨β, hβ⟩ := gradedQuotientHomogeneousBasis (K := ℂ) (HT := A) (H := O)
    lam (fun k => borelStageRes Z k k) hX hi
    (LinearMap.ker_eq_bot.mpr (borelStageRes_injective_low Z 0 0 (by decide) (by decide)))
    (LinearMap.ker_eq_bot.mpr (borelStageRes_injective_low Z 1 1 (by decide) (by decide)))
    hk N b deg c hc
  refine top_unique ?_
  rw [← β.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨z i,(hβ i).symm⟩

end HodgeAtoms
