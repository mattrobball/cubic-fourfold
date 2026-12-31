module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pair_inverse
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triple_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cohomology_cocycle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.induced_iso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.joint_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.joint_biprod
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

/-- Recover the cohomology action from the two projections. -/
theorem actionCohomologyComparison
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (hM : IsDeligneMumford M.X)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (K E L : DerivedCategory (DifferentialStackModules M.X))
      (dE : EquivariantActionGroupoidDescent S T.X hM a E hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a L hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (i : K ⟶ E) (u : K ⟶ L)
      (hm : ∀ j, Mono ((DerivedCategory.homologyFunctor _ j).map (biprod.lift i u)))
      (hp : PerfectAmplitudeComplex M.X hM K)
      (k : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K ⟶
        (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj K)
      (hk : IsIso k)
      (hi : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i ≫ dE.descentIso.hom =
        k ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map i)
      (hu : (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩) hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u ≫ dL.descentIso.hom =
        k ≫ (@dmStackDerivedPullback M.X (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X
          a.smul hM hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).map u),
    ∀ j : ℤ,
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨M.X, M.toBase⟩
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let Q := dmModulePullback a.faceDrop hG hTriple
    let Mult := dmModulePullback a.mulWhisker hG hTriple
    let B := dmModulePullback b hG hTriple
    let m := (dmModulePullbackSquare hTriple hG hG hM a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    let w := (dmModulePullbackSquare hTriple hG hG hM b p a.faceDrop a.smul
      (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    let z := dmModulePullbackSquare hTriple hG hG hM a.mulWhisker a.smul b a.smul a.mul_smul
    let P := dmModulePullback p hM hG
    let A := dmModulePullback a.smul hM hG
    let H := @DerivedCategory.homologyFunctor (DifferentialStackModules M.X) _ _ (smallEtaleHasDerivedCategory M.X) j
    let N := H.obj K
    (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) N ∧
    ∃ y : P.obj N ≅ A.obj N,
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X M.X
          p a.smul hM hG (smallEtaleHasDerivedCategory M.X) (smallEtaleHasDerivedCategory _) K k j y.hom ∧
      Mult.map y.inv ≫ m.inv.app N =
      z.hom.app N ≫ B.map y.inv ≫ w.inv.app N ≫ Q.map y.inv := by
  intro S M a projection hM hG ht K E L dE dL i u hm hp k hk hi hu j
  intro p b Q Mult B m w z P A H N
  refine ⟨(perfectAmplitudeComplex_qc_bounded hM K hp).1 j, ?_⟩
  have hy := actionCohomologyInverseCocycle T M hM a hG ht E dE j
  have hv := actionCohomologyInverseCocycle T M hM a hG ht L dL j
  let y := hy.choose
  let v := hv.choose
  have ey := hy.choose_spec
  have ev := hv.choose_spec
  have src := IsInducedCohomologyLinearization.exists_source_pair
    (α := k) ey.1 ev.1 i u hi hu
  let x := src.choose
  have hx := src.choose_spec
  have hn : Mono (biprod.lift (H.map i) (H.map u)) := by
    constructor
    intro Z g g' h
    refine jointCancelMappedBiprod H i u (hm j) g g' ?_ ?_
    · simpa only [Category.assoc, biprod.lift_fst] using
        congrArg (fun t => t ≫ biprod.fst) h
    · simpa only [Category.assoc, biprod.lift_snd] using
        congrArg (fun t => t ≫ biprod.snd) h
  have hix := IsInducedCohomologyLinearization.isIso hx.1 hk
  refine ⟨asIso x, hx.1, ?_⟩
  have : P.Additive := dmModulePullback_additive p hM hG
  have : Q.Additive := dmModulePullback_additive a.faceDrop hG ht
  have : PreservesFiniteLimits (P ⋙ Q) := actionTripleProjectionExact hM a hG ht
  exact actionPairInverseCocycle m w z (asIso x) y v (H.map i) (H.map u) hn hx.2.1 hx.2.2 ey.2 ev.2

end HodgeAtoms
