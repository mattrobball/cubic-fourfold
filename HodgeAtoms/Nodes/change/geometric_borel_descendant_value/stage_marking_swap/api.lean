module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.adjacent.api
public import HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.stage_swap.api
import all HodgeAtoms.Nodes.«def».iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver (Spec (CommRingCat.of ℂ)))

/-- Proper relabellings of the individual mixed stacks that preserve the virtual
class, exchange the commuting psi operations, and cover the target transposition
give graded symmetry of the polynomial correlator covectors. -/
theorem correlator_adjacent_of_mixed_swap
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (hswap : ∀ (n s : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
      (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s D →
      ∀ (i j : Fin n), j.val = i.val + 1 →
      let c := PUnit.unit
      ∃ (p : D.P ⟶ D.P) (q : StackOver.Hom (Rep D.P) (Rep D.P))
        (r : StackOver.Hom (D.M c) (D.M c))
        (hr : IsProperMorphismDMStacks (D.hM c) (D.hM c) r),
        complexAnalytification.map p ≫ D.p = D.p ∧
        (∀ t, complexAnalytification.map p ≫ D.pr t = D.pr (Equiv.swap i j t)) ∧
        q.left = schemeStackMap p.left ∧
        Nonempty (((show (D.M c).X.toSchPseudofunctor ⟶ (D.M c).X.toSchPseudofunctor
        from r.left) ≫ (show (D.M c).X.toSchPseudofunctor ⟶ (Rep D.P).X.toSchPseudofunctor
        from (D.ev c).left)) ≅ (show (D.M c).X.toSchPseudofunctor ⟶
          (Rep D.P).X.toSchPseudofunctor from (show (D.M c).toOver ⟶ (Rep D.P).toOver from D.ev c ≫ q).left)) ∧
        chowProperPushforward ℂ (D.v c + s) (D.hM c) (D.hM c) r hr
            ((Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c)) =
          (Equiv.ofBijective _ (D.homotopy c)).symm (D.cone c) ∧
        (∀ u d z, chowProperPushforward ℂ (d-1) (D.hM c) (D.hM c) r hr (D.psi c u d z) =
          D.psi c (Equiv.swap i j u) d (chowProperPushforward ℂ d (D.hM c) (D.hM c) r hr z)) ∧
        (∀ u v d z, D.psi c v (d-1) (D.psi c u d z) = D.psi c u (d-1) (D.psi c v d z))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[A] Module.Dual A H)
      (C : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual A H),
      GeometricBorelFundamentalSolutionInputs Y B C →
      ∀ d k (pre post : List H) (x y : H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        C d k (pre ++ x :: y :: post) =
          ((-1 : A) ^ (p * q)) • C d k (pre ++ y :: x :: post) := by
  apply correlator_adjacent_of_stage_perm Y
  intro n d i j hij σ stages mark s x
  let D := (stages s).reindex (fun _ : PUnit.{1} => x)
  obtain ⟨p, q, r, hr, hp, hpr, hq, he, hv, hψ, hc⟩ :=
    hswap n s x.val.2 D (mark s x) i j hij
  refine ⟨p, hp, hpr, ?_⟩
  intro k t h h'
  exact stageEvaluationCycle_pushforward D PUnit.unit p q hq r hr he k (k ∘ σ) t h h'
    (stageCappedCycle_swap_pushforward D PUnit.unit i j r hr hv hψ hc k (t : ℤ) h h')

end HodgeAtoms
