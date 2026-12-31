module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_section
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u


/-- A section of the local lifting sheaf determines the chart, reduction
and base cells for any isomorphic presentations of the two structure maps. -/
theorem traceKernel_local_lift_cells
    {S Y : Scheme.{u}} {X₀ X₁ : Over (AlgSpace.ofScheme.obj S)}
    (p : Y ⟶ S) (f : X₀ ⟶ Over.mk (AlgSpace.ofScheme.map p)) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom)
    (F : StackInGroupoids.Hom (ofAlgSpace X₀.left) (schemeStack Y))
    (h : StackInGroupoids.Hom (ofAlgSpace X₁.left) (schemeStack S))
    (ef : @Iso ((ofAlgSpace X₀.left).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) _
      F (algebraicSpaceStackMap f.left))
    (eh : @Iso ((ofAlgSpace X₁.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      h (algebraicSpaceStackMap X₁.hom)) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let P := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map p) f j hj
    ∀ U (lift : P.obj.obj (op U)),
    let W := (D.choose.functor.obj U).object
    let c := D.choose_spec.choose_spec.choose_spec.choose.app U
    let l := algebraicSpaceStackMap lift.val.left
    let i := algebraicSpaceStackMap j.left
    Nonempty (@Iso ((ofAlgSpace U.object.V).toSchPseudofunctor ⟶
      (ofAlgSpace X₁.left).toSchPseudofunctor) _
      (U.object.v.vcomp i) ((algebraicSpaceStackMap c).vcomp W.v)) ∧
    Nonempty (@Iso ((ofAlgSpace U.object.V).toSchPseudofunctor ⟶
      (schemeStack Y).toSchPseudofunctor) _
      (U.object.v.vcomp F) ((algebraicSpaceStackMap c).vcomp l)) ∧
    Nonempty (@Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) _
      (l.vcomp (schemeStackMap p)) (W.v.vcomp h)) := by
  intro D P U lift W c l i
  obtain ⟨e,d⟩ := localLiftSheaf_reduction (AlgSpace.ofScheme.map p) f j hj U lift
  refine ⟨⟨eqToIso e⟩,
    ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.object.v ef ≪≫ eqToIso d⟩,
    ⟨eqToIso ?_ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v eh.symm⟩⟩
  apply strongTrans_eq_of_pt
  intro T x
  have hw := D.choose_spec.choose_spec.choose_spec.choose_spec.2.1 (D.choose.functor.obj U)
  have eq : lift.val.left.hom ≫ (AlgSpace.ofScheme.map p).hom =
      homOfStrongTrans W.v ≫ X₁.hom.hom := by
    rw [← hw]
    exact congrArg (fun a => a.hom) lift.val.w
  exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq

end HodgeAtoms.Stack
