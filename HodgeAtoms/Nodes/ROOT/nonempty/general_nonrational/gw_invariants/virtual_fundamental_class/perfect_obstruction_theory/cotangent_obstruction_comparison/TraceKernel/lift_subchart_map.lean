module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_section
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.square_ring_map_section_pairs
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u


set_option backward.isDefEq.respectTransparency false in
theorem traceKernel_lift_subchart_map
    {S Y : Scheme.{u}} {X₀ X₁ : Over (AlgSpace.ofScheme.obj S)}
    (p : Y ⟶ S) (f : X₀ ⟶ Over.mk (AlgSpace.ofScheme.map p)) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom)
    (F : StackInGroupoids.Hom (ofAlgSpace X₀.left) (schemeStack Y))
    (ef : @Iso ((ofAlgSpace X₀.left).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) _
      F (algebraicSpaceStackMap f.left)) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let P := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map p) f j hj
    ∀ U (lift : P.obj.obj (op U)) A (m : A ⟶ U),
    let W := (D.choose.functor.obj U).object
    let c := D.choose_spec.choose_spec.choose_spec.choose.app A
    let l := algebraicSpaceStackMap lift.val.left
    let hX := algebraicSpace_isDeligneMumford X₀.left
    let hX' := algebraicSpace_isDeligneMumford X₁.left
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let hW := algebraicSpace_isDeligneMumford W.V
    let B := (sliceForgetFunctor hX' W).obj (Over.mk (D.choose.functor.map m).hom)
    ∀ (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
      (k : B.V ⟶ Z.V),
    k.hom ≫ homOfStrongTrans Z.v = (P.obj.map m.op lift).val.left.hom →
    ∃ (p₀ : (sectionPairPresheaf F Z hY hX).obj (op A.object))
      (p' : (sectionPairPresheaf l Z hY hW).obj (op B)),
      p₀.1 = c ≫ k ∧ p'.1 = k := by
  intro D P U lift A m W c l hX hX' hY hW B Z k hk
  have hmap : (P.obj.map m.op lift).val.left =
      (D.choose.functor.map m).hom.φ ≫ lift.val.left := rfl
  have heq' : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom k.hom) Z.v =
      Pseudofunctor.StrongTrans.vcomp B.v l := by
    apply strongTrans_eq_of_pt
    intro T x
    have eq : k.hom ≫ homOfStrongTrans Z.v =
        ((D.choose.functor.map m).hom.φ).hom ≫ lift.val.left.hom :=
      hk.trans (congrArg (fun a => a.hom) hmap)
    exact congrArg (fun a => a.app (op T)
      (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  obtain ⟨-, dA⟩ := localLiftSheaf_reduction (AlgSpace.ofScheme.map p) f j hj A
    (P.obj.map m.op lift)
  have e1 : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (c ≫ k).hom) Z.v =
      Pseudofunctor.StrongTrans.vcomp (algebraicSpaceStackMap c)
        (algebraicSpaceStackMap (P.obj.map m.op lift).val.left) := by
    apply strongTrans_eq_of_pt
    intro T x
    have eq : (c ≫ k).hom ≫ homOfStrongTrans Z.v =
        c.hom ≫ (P.obj.map m.op lift).val.left.hom :=
      congrArg (fun a => c.hom ≫ a) hk
    exact congrArg (fun a => a.app (op T)
      (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  have e3 : Pseudofunctor.StrongTrans.vcomp A.object.v (algebraicSpaceStackMap f.left) =
      Pseudofunctor.StrongTrans.vcomp A.object.v F := by
    apply strongTrans_eq_of_modification_ofAlgSpace
    exact ⟨(Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A.object.v ef.symm).hom.as⟩
  have e0 : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (c ≫ k).hom) Z.v =
      Pseudofunctor.StrongTrans.vcomp A.object.v F := e1.trans (dA.symm.trans e3)
  refine ⟨⟨c ≫ k, eqToIso e0⟩, ⟨k, eqToIso heq'⟩, rfl, rfl⟩

end HodgeAtoms.Stack
