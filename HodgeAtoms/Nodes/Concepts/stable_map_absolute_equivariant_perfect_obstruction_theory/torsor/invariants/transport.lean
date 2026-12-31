module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- The local extension corresponds under étale base change to the
given kernel-pair identification from the lifted point. -/
def DmIsLiftEdgeExtension
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    ∀ _e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    (S.obj M ⟶ V.obj (G.obj M)) → Prop := by
  intro R hR a b L U e w u G S V t
  exact
    let D := twoFibreProductStack c u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
    let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
    let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
    let δ := dmModuleSquareOfCell c d u q (twoFibreProductComm c u) hZ hP w hD
    (dmModulePullback q w hD).map t ≫ δ.inv.app (G.obj M) ≫
      (dmModulePullback d hP hD).map ((dmModulePullbackAdj c hZ hP).counit.app M) =
      (dmModuleLiftEdge c hP hZ l M e).hom

/-- The transition extends from the lifted point to a monomorphism into
the direct image pulled to the chart. -/
theorem dmLiftEdgeExtension
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    ∃ t : S.obj M ⟶ V.obj (G.obj M), Mono t ∧ DmIsLiftEdgeExtension c hP hZ l M e t := by
  intro R hR a b L U e w u G S V
  let D := twoFibreProductStack c u
  let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford c u hP hZ w
  let d : StackInGroupoids.Hom D P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c u
  let q : StackInGroupoids.Hom D (schemeStack W) := TauCeti.Stack.twoFiberProduct.snd.{1,0} c u
  let edge := dmModuleLiftEdge c hP hZ l M e
  obtain ⟨t,ht⟩ := (dmModuleMateEvaluation c u hP hZ w hc he M (S.obj M)).surjective edge.hom
  refine ⟨t, ?_, ht⟩
  let idW := Pseudofunctor.StrongTrans.id (schemeStack W).toSchPseudofunctor
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack W).toSchPseudofunctor) (G := Z.toSchPseudofunctor)) (l.vcomp c) (idW.vcomp u) :=
    (leftUnitor (B := SchPseudofunctor.{0}) u).symm
  let sec : StackInGroupoids.Hom (schemeStack W) D :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} c u l idW cell
  have hf := dmModulePullback_faithful_of_section q w hD sec
    (twoFiberProduct_lift_comp_snd_eq l idW cell)
  have hm : Mono ((dmModulePullback q w hD).map t) := mono_of_mono_fac ht
  exact (dmModulePullback q w hD).mono_of_mono_map hm

end HodgeAtoms
