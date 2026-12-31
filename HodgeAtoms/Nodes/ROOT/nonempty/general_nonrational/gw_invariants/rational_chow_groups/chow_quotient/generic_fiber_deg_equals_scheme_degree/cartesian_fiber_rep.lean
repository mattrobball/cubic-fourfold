module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change_rep.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
import Mathlib.CategoryTheory.Triangulated.Adjunction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme chart in a two-Cartesian square represents every further scheme
base change, with the original scheme pullback projection as structure map.
The base-change construction follows `spaceRep_baseChange_schemeStackMap`, using
TauCeti's two-fibre-product comparison without its unused finiteness hypothesis. -/
@[blueprint "two_cartesian_scheme_pullback_rep"]
theorem twoCartesian_schemePullback_rep
    {W V : StackInGroupoids.{u}} {U_W U_V : Scheme.{u}}
    {q : StackInGroupoids.Hom W V} {h : U_W ⟶ U_V}
    {aW : StackInGroupoids.Hom (schemeStack U_W) W}
    {aV : StackInGroupoids.Hom (schemeStack U_V) V}
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q aV)
    {T : Scheme.{u}} (g : T ⟶ U_V) :
    ∃ (R : SpaceRep q ((HodgeAtoms.schemeStackMap g).vcomp aV))
      (e : yoneda.obj (Limits.pullback h g) ≅ R.space),
      yoneda.preimage (e.hom ≫ R.toBase) = Limits.pullback.snd h g := by
  classical
  obtain ⟨cell, hL⟩ := hcart.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q aV aW (HodgeAtoms.schemeStackMap h) cell
  let R : SpaceRep q aV :=
    { space := yoneda.obj U_W
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U_W
      equiv := fun b => (L.app ⟨b⟩).toFunctor
      isEquivalence := hL
      naturality := fun u => Cat.Hom.toNatIso (L.naturality u.toLoc) }
  have hbase₀ : yoneda.preimage ((Iso.refl _).hom ≫ R.toBase) = h := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change R.toBase.app b x = (yoneda.map h).app b x
    rw [SpaceRep.toBase_app]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_V) b
      (((HodgeAtoms.schemeStackMap h).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))) = _
    erw [HodgeAtoms.schemeStackMap_def h,
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
  let e : yoneda.obj U_W ≅ R.space := Iso.refl _
  let U_W' : Scheme.{u} := CategoryTheory.Limits.pullback h g
  let fst' : U_W' ⟶ U_W := CategoryTheory.Limits.pullback.fst h g
  let snd' : U_W' ⟶ T := CategoryTheory.Limits.pullback.snd h g
  have hpull : IsPullback fst' snd' h g := IsPullback.of_hasPullback h g
  obtain ⟨eCart, ep, eq, -⟩ :=
    HodgeAtoms.Stack.schemeStackCartesianComparison h g snd' fst' hpull
  let Lmap := eCart.hom
  have hL :
      (∀ b : Scheme.{u}ᵒᵖ, ((Lmap.app ⟨b⟩).toFunctor).IsEquivalence) ∧
        (∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack U_W').toSchPseudofunctor.obj ⟨b⟩),
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap h) (HodgeAtoms.schemeStackMap g)).app ⟨b⟩).toFunctor.obj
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
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
      exact hom_eq (yoneda.obj T) ((eq.hom.as.app ⟨b⟩).toNatTrans.app x)
  have hg' : yoneda.map h = e.hom ≫ R.toBase := by
    rw [← hbase₀, yoneda.map_preimage]
  obtain ⟨E, hE⟩ :=
    HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare q g aV R U_W e h hg'
  let Rc : SpaceRep q ((HodgeAtoms.schemeStackMap g).vcomp aV) :=
    { space := yoneda.obj U_W'
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U_W'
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
      CategoryTheory.Limits.pullback.snd h g := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change Rc.toBase.app b x = (yoneda.map snd').app b x
    rw [SpaceRep.toBase_app]
    let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U_W')).obj ⟨b⟩ :=
      ⟨⟨x⟩⟩
    have hEproj := hE.2 b ((Lmap.app ⟨b⟩).toFunctor.obj x₀)
    have hLproj := hL.2 b x₀
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q
        ((HodgeAtoms.schemeStackMap g).vcomp aV)).app ⟨b⟩).toFunctor.obj
          ((E.app ⟨b⟩).toFunctor.obj ((Lmap.app ⟨b⟩).toFunctor.obj x₀))) =
      (yoneda.map snd').app b x
    rw [hEproj, hLproj]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
        (((Pseudofunctor.ofPresheafMap (P := yoneda.obj U_W')
          (Q := yoneda.obj T) (yoneda.map snd')).app ⟨b⟩).toFunctor.obj x₀) =
      (yoneda.map snd').app b x
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    rfl
  exact ⟨Rc, Iso.refl _, hbase⟩


end HodgeAtoms.Stack
