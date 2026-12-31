module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The scheme pullback represents the fibre of a scheme-stack map over a
scheme point: the comparison equivalence of `schemeStackCartesianComparison`
for the pullback square `pullback ρ φ` exhibits `yoneda.obj (pullback ρ φ)`
as a space representation of `schemeStackMap ρ` over `schemeStackMap φ`,
with base projection the second pullback projection. Step of
`finitePointFiberDegree_schemePullback_finrank`. -/
@[blueprint "scheme_pullback_space_rep"]
theorem spaceRep_schemePullback {T U H : Scheme.{u}} (ρ : U ⟶ H)
    (φ : T ⟶ H) :
    ∃ (R : SpaceRep (HodgeAtoms.schemeStackMap ρ)
        (HodgeAtoms.schemeStackMap φ))
      (e : yoneda.obj (Limits.pullback ρ φ) ≅ R.space),
      yoneda.preimage (e.hom ≫ R.toBase) =
        Limits.pullback.snd ρ φ := by
  obtain ⟨eCart, -, eq, -⟩ :=
    HodgeAtoms.Stack.schemeStackCartesianComparison ρ φ
      (Limits.pullback.snd ρ φ) (Limits.pullback.fst ρ φ)
      (IsPullback.of_hasPullback ρ φ)
  let R : SpaceRep (HodgeAtoms.schemeStackMap ρ)
      (HodgeAtoms.schemeStackMap φ) :=
    { space := yoneda.obj (Limits.pullback ρ φ)
      isAlgebraicSpace :=
        TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
      equiv := fun b => (eCart.hom.app ⟨b⟩).toFunctor
      isEquivalence := by
        intro b
        let η := Iso.mk (eCart.unit.hom.as.app ⟨b⟩) (eCart.unit.inv.as.app ⟨b⟩)
          (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.hom_inv_id)
          (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.inv_hom_id)
        let eps := Iso.mk (eCart.counit.hom.as.app ⟨b⟩)
          (eCart.counit.inv.as.app ⟨b⟩)
          (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.hom_inv_id)
          (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.inv_hom_id)
        apply Functor.IsEquivalence.mk' (eCart.inv.app ⟨b⟩).toFunctor
        · simpa using CategoryTheory.Cat.Hom.toNatIso η
        · simpa using CategoryTheory.Cat.Hom.toNatIso eps
      naturality := fun {b b'} u =>
        Cat.Hom.toNatIso (eCart.hom.naturality u.toLoc) }
  refine ⟨R, Iso.refl _, ?_⟩
  apply yoneda.map_injective
  rw [yoneda.map_preimage]
  ext b x
  change R.toBase.app b x = (yoneda.map (Limits.pullback.snd ρ φ)).app b x
  rw [SpaceRep.toBase_app]
  let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (Limits.pullback ρ φ))).obj ⟨b⟩ := ⟨⟨x⟩⟩
  have hobj : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (HodgeAtoms.schemeStackMap ρ)
        (HodgeAtoms.schemeStackMap φ)).app ⟨b⟩).toFunctor.obj
        ((eCart.hom.app ⟨b⟩).toFunctor.obj x₀) =
      ((HodgeAtoms.schemeStackMap
        (Limits.pullback.snd ρ φ)).app ⟨b⟩).toFunctor.obj x₀ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj T) b).injective
    exact hom_eq (yoneda.obj T)
      ((eq.hom.as.app ⟨b⟩).toNatTrans.app x₀)
  change Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj T) b
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (HodgeAtoms.schemeStackMap ρ)
        (HodgeAtoms.schemeStackMap φ)).app ⟨b⟩).toFunctor.obj
        ((eCart.hom.app ⟨b⟩).toFunctor.obj x₀)) =
    (yoneda.map (Limits.pullback.snd ρ φ)).app b x
  rw [hobj]
  change Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj T) b
      (((Pseudofunctor.ofPresheafMap
        (P := yoneda.obj (Limits.pullback ρ φ))
        (Q := yoneda.obj T)
        (yoneda.map (Limits.pullback.snd ρ φ))).app ⟨b⟩).toFunctor.obj x₀) =
    (yoneda.map (Limits.pullback.snd ρ φ)).app b x
  rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
  rfl

end HodgeAtoms.Stack
