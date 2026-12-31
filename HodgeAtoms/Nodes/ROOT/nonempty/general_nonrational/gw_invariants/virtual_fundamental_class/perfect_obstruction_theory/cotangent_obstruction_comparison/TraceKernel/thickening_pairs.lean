module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u


set_option quotPrecheck false in
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a thickened subchart to the original subchart
defines compatible section pairs on both the ambient site and the slice. -/
theorem traceKernel_thickening_pairs {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.hom)
    {A U : Charts X} (m : A ⟶ U) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let E := D.choose.functor
    let c := D.choose_spec.choose_spec.choose_spec.choose
    let W := (E.obj U).object
    let R := (E.obj A).object
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := algebraicSpace_isDeligneMumford X'
    let hU := algebraicSpace_isDeligneMumford U.object.V
    let hW := algebraicSpace_isDeligneMumford W.V
    let A₀ := (sliceForgetFunctor hX U.object).obj (Over.mk m.hom)
    let B := (sliceForgetFunctor hX' W).obj (Over.mk (E.map m).hom)
    ∃ (t : (sectionPairPresheaf (algebraicSpaceStackMap (c.app U)) B hW hU).obj (op A₀))
      (q : (sectionPairPresheaf (algebraicSpaceStackMap j) R hX' hX).obj (op A.object))
      (q' : (sectionPairPresheaf W.v R hX' hW).obj (op B)),
      t.1 = c.app A ∧ q.1 = c.app A ∧ q'.1 = 𝟙 R.V := by
  intro D E c W R hX hX' hU hW A₀ B
  obtain ⟨hv,hw,hc,-⟩ := D.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨⟨c.app A,eqToIso ?_⟩,⟨c.app A,eqToIso ?_⟩,⟨𝟙 R.V,eqToIso ?_⟩,rfl,rfl,rfl⟩
  · apply strongTrans_eq_of_pt
    intro T x
    have eq : (c.app A).hom ≫ (E.map m).hom.φ.hom = m.hom.φ.hom ≫ (c.app U).hom :=
      congrArg (fun a => a.hom) (c.naturality m).symm
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  · apply strongTrans_eq_of_pt
    intro T x
    have eq : (c.app A).hom ≫ homOfStrongTrans (E.obj A).object.v =
        homOfStrongTrans A.object.v ≫ j.hom := by
      rw [← hw (E.obj A), ← hv A]
      exact congrArg (fun a => a.hom) (hc A).w
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) eq
  · apply strongTrans_eq_of_pt
    intro T x
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x))
      (etaleSiteHom_φ_hom_comp (E.map m).hom).symm

end HodgeAtoms.Stack
