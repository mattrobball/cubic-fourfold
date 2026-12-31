module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change_rep.compare
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import Mathlib.CategoryTheory.Triangulated.Adjunction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base-changing a scheme representation of a fibre over an arbitrary scheme along a morphism
`s : L ⟶ B` yields a representation of the fibre over the composite leg `h_s ≫ r`, representing
it by the pullback of the original representing scheme. -/
@[blueprint "space_rep_baseChange_schemeStackMap"]
theorem spaceRep_baseChange_schemeStackMap
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {B L : Scheme.{u}} (s : L ⟶ B)
    (r : StackInGroupoids.Hom (schemeStack B) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (hfinite : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (Rc : SpaceRep p ((HodgeAtoms.schemeStackMap s).vcomp r))
      (ec : yoneda.obj
        (CategoryTheory.Limits.pullback (C := Scheme.{u})
          (yoneda.preimage (e.hom ≫ R.toBase)) s) ≅ Rc.space),
      yoneda.preimage (ec.hom ≫ Rc.toBase) =
        CategoryTheory.Limits.pullback.snd (C := Scheme.{u})
          (yoneda.preimage (e.hom ≫ R.toBase)) s := by
  classical
  let g : Scheme.Hom T B := yoneda.preimage (e.hom ≫ R.toBase)
  let T' : Scheme.{u} := CategoryTheory.Limits.pullback g s
  let fst' : T' ⟶ T := CategoryTheory.Limits.pullback.fst g s
  let snd' : T' ⟶ L := CategoryTheory.Limits.pullback.snd g s
  have hpull : IsPullback fst' snd' g s := IsPullback.of_hasPullback g s
  obtain ⟨eCart, ep, eq, -⟩ :=
    HodgeAtoms.Stack.schemeStackCartesianComparison g s snd' fst' hpull
  let Lmap := eCart.hom
  have hL :
      (∀ b : Scheme.{u}ᵒᵖ, ((Lmap.app ⟨b⟩).toFunctor).IsEquivalence) ∧
        (∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap s)).app ⟨b⟩).toFunctor.obj
              ((Lmap.app ⟨b⟩).toFunctor.obj x) =
            ((HodgeAtoms.schemeStackMap snd').app ⟨b⟩).toFunctor.obj x) := by
    refine ⟨?_, ?_⟩
    · intro b
      have η := Iso.mk (eCart.unit.hom.as.app ⟨b⟩) (eCart.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.inv_hom_id)
      have ε := Iso.mk (eCart.counit.hom.as.app ⟨b⟩) (eCart.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.inv_hom_id)
      apply Functor.IsEquivalence.mk' (eCart.inv.app ⟨b⟩).toFunctor
      · simpa using CategoryTheory.Cat.Hom.toNatIso η
      · simpa using CategoryTheory.Cat.Hom.toNatIso ε
    · intro b x
      apply pt_injective (P := yoneda.obj L)
      exact hom_eq (yoneda.obj L) ((eq.hom.as.app ⟨b⟩).toNatTrans.app x)
  have hg' : yoneda.map g = e.hom ≫ R.toBase := yoneda.map_preimage _
  let E := Classical.choose
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare p s r R T e g hg')
  have hE := Classical.choose_spec
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare p s r R T e g hg')
  let Rc : SpaceRep p ((HodgeAtoms.schemeStackMap s).vcomp r) :=
    { space := yoneda.obj T'
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T'
      equiv := fun b => (Lmap.app ⟨b⟩).toFunctor ⋙ (E.app ⟨b⟩).toFunctor
      isEquivalence := by
        intro b
        let _ : ((Lmap.app ⟨b⟩).toFunctor).IsEquivalence := hL.1 b
        let _ : ((E.app ⟨b⟩).toFunctor).IsEquivalence := hE.1 b
        let eL := Functor.asEquivalence ((Lmap.app ⟨b⟩).toFunctor)
        let eE := Functor.asEquivalence ((E.app ⟨b⟩).toFunctor)
        change (eL.trans eE).functor.IsEquivalence
        infer_instance
      naturality := fun {b b'} u =>
        Cat.Hom.toNatIso ((Lmap.vcomp E).naturality u.toLoc) }
  have hbase : yoneda.preimage ((Iso.refl _).hom ≫ Rc.toBase) =
      CategoryTheory.Limits.pullback.snd g s := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change Rc.toBase.app b x = (yoneda.map snd').app b x
    rw [SpaceRep.toBase_app]
    let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T')).obj ⟨b⟩ :=
      ⟨⟨x⟩⟩
    have hEproj := hE.2 b ((Lmap.app ⟨b⟩).toFunctor.obj x₀)
    have hLproj := hL.2 b x₀
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj L) b
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        ((HodgeAtoms.schemeStackMap s).vcomp r)).app ⟨b⟩).toFunctor.obj
          ((E.app ⟨b⟩).toFunctor.obj ((Lmap.app ⟨b⟩).toFunctor.obj x₀))) =
      (yoneda.map snd').app b x
    rw [hEproj, hLproj]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj L) b
        (((Pseudofunctor.ofPresheafMap (P := yoneda.obj T')
          (Q := yoneda.obj L) (yoneda.map snd')).app ⟨b⟩).toFunctor.obj x₀) =
      (yoneda.map snd').app b x
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    rfl
  exact ⟨Rc, Iso.refl _, hbase⟩

end HodgeAtoms.Stack
