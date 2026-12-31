module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.api
public import HodgeAtoms.Nodes.def.chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_cycle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A proper decomposition of the ordinary capped Chow class on the
moduli stack gives the corresponding sum on the ordinary evaluation power. -/
theorem verticalCycleClassSum {C I : Type*} [Fintype I] {n a b : ℕ} {Y B : TopCat}
    (V : SmoothProjectiveComplexVariety) (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (A : FiniteBorelDescendantStage C n a b Y B) (x : I → C) (k : Fin n → ℕ)
    (t : ℕ) (ht : descendantCycleDim V n k β = Int.ofNat t)
    (hx : ∀ i, (stageCappedCycle A (x i) k).1 = (t : ℤ)) :
    let M := stableMapDMRealization V n β
    let hS := stableMapDMRealization_properties.{0} V n β
    let hM : IsSeparatedDMFiniteType M := ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.1⟩
    ∀ (q : ∀ i, StackOver.Hom (A.M (x i)) M)
      (hq : ∀ i, IsProperMorphismDMStacks (A.hM (x i)) hM (q i))
      (c : I → (A.P ⟶ schemePower V.over n)),
      (∀ i (U : Scheme.{0}) (w : (A.M (x i)).X.toSchPseudofunctor.obj ⟨op U⟩),
        ((schemeStackMap (c i).left).app ⟨op U⟩).toFunctor.obj
          (((A.ev (x i)).left.app ⟨op U⟩).toFunctor.obj w) =
        ((evaluationProductMorphism V n β).left.app ⟨op U⟩).toFunctor.obj
          (((q i).left.app ⟨op U⟩).toFunctor.obj w)) →
      descendantPsiCapClass V n β k (t : ℤ) =
        ∑ i, chowProperPushforward ℂ (t : ℤ) (A.hM (x i)) hM (q i) (hq i)
          (hx i ▸ (stageCappedCycle A (x i) k).2) →
      descendantCycleClass V n k β t ht =
        ∑ i, homologyMap ℚ (2*t) (complexAnalytification.map (c i))
          (stageEvaluationCycle A (x i) k t (hx i)) := by
  intro M hS hM q hq c he hs
  let := A.integral
  let := A.noetherian
  let := A.projective
  let := A.finiteType
  let Z := schemePower V.over n
  have hp := schemePower_projective_integral V n
  let : AlgebraicGeometry.IsIntegral Z.left := hp.1
  let : IsLocallyNoetherian Z.left := hp.2.1
  let : IsProjective Z.hom := hp.2.2.1
  let : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hp.2.2.2.1
  have hZ := @schemeStackOver_dm_ft _ Z hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  let ev := evaluationProductMorphism V n β
  have hev := properDMStack_hom_isProper hM hZ hS.2.2.2.2.2 ev
  let e := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (t : ℤ)).choose
  let cl : rationalChowGroup (schemeStack Z.left) (t : ℤ) →ₗ[ℚ]
      Homology ℚ (TopCat.of (ComplexPoint Z)) (2*t) :=
    (projectiveCycleClass Z (t : ℤ)).comp (e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
  rw [descendantCycleClass_eq_projectiveCycleClass]
  change cl (chowProperPushforward ℂ (t : ℤ) hM hZ ev hev (descendantPsiCapClass V n β k _)) = _
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  let z : rationalChowGroup (A.M (x i)).X (t : ℤ) := hx i ▸ (stageCappedCycle A (x i) k).2
  have hcomp := dmStackProperComposition (A.hM (x i)) hM hZ (q i) ev (hq i) hev
  have hmap := homologyMap_evaluationCycle_of_map A.P Z (c i) (A.M (x i)) (A.hM (x i)) A.hP hZ
    (A.ev (x i)) (A.proper (x i)) _ hcomp (he i) t z
  refine hmap.trans ?_
  exact congrArg (fun r => cl r) (LinearMap.congr_fun (chowProperPushforward_comp ℂ (t : ℤ)
    (A.hM (x i)) hM hZ (q i) ev (hq i) hev).2 z)

end HodgeAtoms
