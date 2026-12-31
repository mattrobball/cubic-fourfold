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
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.compatible
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.equalizes
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- The invariant evaluation becomes an isomorphism on any lift of
an étale chart, by the kernel-pair cocycle. -/
theorem dmInvariantEvaluationAtLift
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
    let _F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M, dmModuleKernelCocycle c hP hZ M e →
    let A := dmModulePullbackAdj c hZ hP
    let B := dmModulePullbackAdj (a.vcomp c) hZ hR
    let α := (dmModulePullbackComp a c hR hP hZ).symm
    InvariantEvalIso A B α θ e (dmModulePullback l hP (schemeStack_isDeligneMumford W)) := by
  intro R hR a b F L U θ e h A B α
  let w := schemeStack_isDeligneMumford W
  let V := dmModulePullback (l.vcomp c) hZ w
  have hv : PreservesFiniteLimits V := by
    dsimp only [V]
    rw [dmModulePullback_def]
    exact (etaleModulePullback_exact_and_kInjective (l.vcomp c) hZ w he).1
  obtain ⟨t,ht,ht'⟩ := dmLiftEdgeExtension c hP hZ hc l he M e
  refine invariantEvalIso_of_extension (F := F) (L := L) (U := U) (M := M)
    A B α θ e (dmModulePullback l hP w) V (dmModulePullbackComp l c w hP hZ) t ?_ ?_
  · exact (dmLiftEdgeEqualizes c hP hZ hc l he M e t ht' h)
  · exact (dmLiftEdgeCompatible c hP hZ hc l he M e t ht')

end HodgeAtoms
