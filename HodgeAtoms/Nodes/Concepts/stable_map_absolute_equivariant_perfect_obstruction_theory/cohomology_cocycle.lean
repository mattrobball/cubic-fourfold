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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.face_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_square_inv
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.induced_conjugate
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

/-- Transport one ambient derived cocycle through flat pullback on cohomology. -/
theorem actionCohomologyInverseCocycle
    (T : Grp (Over (Spec (.of ℂ)))) [IsAffineHom T.X.hom] [Smooth T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    (M : StackOver (Spec (.of ℂ))) (hM : IsDeligneMumford M.X)
    (a : DmStackGroupAction (G := T.X) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    (K : DerivedCategory (DifferentialStackModules M.X))
    (d : EquivariantActionGroupoidDescent (Spec (.of ℂ)) T.X hM a K hG
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (j : ℤ) :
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
    ∃ y : P.obj N ≅ A.obj N,
      @IsInducedCohomologyLinearization (groupSchemeActionProduct T.X ⟨M.X, M.toBase⟩).X M.X
          p a.smul hM hG (smallEtaleHasDerivedCategory M.X) (smallEtaleHasDerivedCategory _) K d.descentIso.hom j y.hom ∧
      Mult.map y.inv ≫ m.inv.app N =
      z.hom.app N ≫ B.map y.inv ≫ w.inv.app N ≫ Q.map y.inv := by
  intro p b Q Mult B m w z P A H N
  have hflat := schemeStackMap_representableFlat T.X.hom
  have hp := twoFibreProductSnd_isRepresentableWith (groupToBase (G := T.X)) M.toBase hflat
  have ha := isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a) hflat
  have faces := actionFacePullbacksExact T M hM a hG hTriple
  have cp := actionFlatHomologyIso hM hG p hp j
  have ca := actionFlatHomologyIso hM hG a.smul ha j
  have cm := actionFlatHomologyIso hG hTriple a.mulWhisker faces.1 j
  have cq := actionFlatHomologyIso hG hTriple a.faceDrop faces.2.1 j
  have cb := actionFlatHomologyIso hG hTriple b faces.2.2 j
  let J := DerivedCategory.homologyFunctor
    (DifferentialStackModules (groupSchemeActionProduct T.X M).X) j
  let HH := DerivedCategory.homologyFunctor
    (DifferentialStackModules (tripDom (G := T.X) M.toBase)) j
  let y := cp.choose.app K ≪≫ J.mapIso d.descentIso ≪≫ (ca.choose.app K).symm
  refine ⟨y, ?_, ?_⟩
  · exact inducedCohomologyOfComparisonsIso hM hG p a.smul K j d.descentIso
      cp.choose cp.choose_spec ca.choose ca.choose_spec
  have hr := actionPullbackHomologySquare hM hG hTriple
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) K j
    cp.choose cp.choose_spec cp.choose cp.choose_spec cm.choose cm.choose_spec cq.choose cq.choose_spec
  have hs := actionPullbackHomologySquareInv hM hG hTriple d.faceDropAction K j
    ca.choose ca.choose_spec cp.choose cp.choose_spec cq.choose cq.choose_spec cb.choose cb.choose_spec
  have ht := actionPullbackHomologySquareInv hM hG hTriple a.mul_smul.symm K j
    ca.choose ca.choose_spec ca.choose ca.choose_spec cb.choose cb.choose_spec cm.choose cm.choose_spec
  have hc := d.descentCocycle
  dsimp only at hc
  rw [actionGroupoidCocycleIso_eq] at hc
  have hfull := hc.trans (dmDerivedCocycleIso_eq hM hG hTriple
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) d.faceDropAction a.mul_smul.symm K d.descentIso)
  exact actionCocycleHomologyTransport J HH cm.choose cq.choose cb.choose
    (cp.choose.app K) (ca.choose.app K) d.descentIso
    (dmDerivedPullbackSquareIso hM hG hG hTriple (a.mulWhisker_snd.trans a.faceDrop_snd.symm) K)
    (dmDerivedPullbackSquareIso hM hG hG hTriple d.faceDropAction K)
    (dmDerivedPullbackSquareIso hM hG hG hTriple a.mul_smul.symm K)
    (m.inv.app N) (w.inv.app N) (z.hom.app N) hr hs ht hfull

end HodgeAtoms
