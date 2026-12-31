module

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.evaluation_cycle
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integration

/-!
# Finite-stage descendant coefficients whose evaluation map is preserved by a self-map

If the evaluation map to the target `P` of a finite Borel stage is unchanged by a self-map `c` of
`P` over the base, then the descendant coefficient of a list of insertions depends only on the
pullback of their product along `c`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Two lists of insertions have the same finite-stage descendant coefficient if integration of
their products agrees on the evaluation cycle of every Chow class. -/
theorem finiteBorelDescendantCoefficient_congr
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat.{0}} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma gamma' : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ)
    (h : letI := stage.hausdorff
      letI := stage.charts
      letI := stage.compact
      letI := stage.integral
      letI := stage.noetherian
      letI := stage.projective
      letI := stage.finiteType
      ∀ (i : classes) (t : ℕ) (x : rationalChowGroup (stage.M i).X (t : ℤ)),
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ stage.P.left (t : ℤ)).choose
      let z : Homology ℚ (TopCat.of (ComplexPoint stage.P)) (2 * t) :=
        projectiveCycleClass stage.P (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (stage.hM i) stage.hP (stage.ev i) (stage.proper i) x))
      virtualBorelPushforward ℂ b (2 * t) stage.orientation stage.p (qToCHomology _ (2 * t) z)
          (externalCupProduct ℂ n stage.pr gamma) =
        virtualBorelPushforward ℂ b (2 * t) stage.orientation stage.p (qToCHomology _ (2 * t) z)
          (externalCupProduct ℂ n stage.pr gamma')) :
    finiteBorelDescendantCoefficient d classes numerical represented support stage gamma k =
      finiteBorelDescendantCoefficient d classes numerical represented support stage gamma' k := by
  classical
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  unfold finiteBorelDescendantCoefficient
  by_cases h0 : d = 0 ∧ n < 3
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    split_ifs with ht
    · exact h i _ _
    · rfl

/-- **Insertions seen through a self-map of the target.** Suppose that a self-map `c` of the
target `P` of a finite Borel stage, over the base, preserves the evaluation morphisms on objects.
If two lists of insertions have the same product after pullback along `c`, then their descendant
coefficients agree. -/
theorem finiteBorelDescendantCoefficient_eq_of_self_map
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat.{0}} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma gamma' : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ)
    (c : stage.P ⟶ stage.P)
    (hp : complexAnalytification.map c ≫ stage.p = stage.p)
    (hev : ∀ (i : classes) (U : Scheme.{0}) (x : (stage.M i).X.toSchPseudofunctor.obj ⟨op U⟩),
      ((schemeStackMap c.left).app ⟨op U⟩).toFunctor.obj
        (((stage.ev i).left.app ⟨op U⟩).toFunctor.obj x) =
          ((stage.ev i).left.app ⟨op U⟩).toFunctor.obj x)
    (hprod : externalCupProduct ℂ n (fun i => complexAnalytification.map c ≫ stage.pr i) gamma =
      externalCupProduct ℂ n (fun i => complexAnalytification.map c ≫ stage.pr i) gamma') :
    finiteBorelDescendantCoefficient d classes numerical represented support stage gamma k =
      finiteBorelDescendantCoefficient d classes numerical represented support stage gamma' k := by
  refine finiteBorelDescendantCoefficient_congr d classes numerical represented support stage
    gamma gamma' k ?_
  letI := stage.hausdorff
  letI := stage.charts
  letI := stage.compact
  letI := stage.integral
  letI := stage.noetherian
  letI := stage.projective
  letI := stage.finiteType
  intro i t x e z
  have hz : homologyMap ℚ (2 * t) (complexAnalytification.map c) z = z :=
    homologyMap_evaluationCycle_of_self_map stage.P c (stage.M i) (stage.hM i)
      stage.hP (stage.ev i) (stage.proper i) (hev i) t x
  refine (virtualBorelPushforward_self_map b (2 * t) stage.orientation
    (complexAnalytification.map c) stage.p hp z hz n stage.pr gamma).trans
    (Eq.trans ?_ (virtualBorelPushforward_self_map b (2 * t) stage.orientation
      (complexAnalytification.map c) stage.p hp z hz n stage.pr gamma').symm)
  rw [hprod]

end HodgeAtoms
