module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism `m` from the algebraic space of a scheme coproduct to the space of a chart `U`
with property `P`, whose restriction to each summand is the presentation of a chart `W' k` over
`U` followed by its structure map, restricts along each coproduct inclusion to the transported
chart map of `W' k`, up to an invertible modification. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object_structure_map_restrict"]
theorem coproductChart_structureMap_restrict (X : SchPseudofunctor.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X P) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u}) (W' : I → Over U)
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (m : AlgSpace.ofScheme.obj (∐ A) ⟶ U.V)
    (hm : ∀ k, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ m =
      (e k).inv ≫ EtaleSiteHom.φ (W' k).hom) (k : I) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (A k)).toSchPseudofunctor) (G := X))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A k))
        (CategoryTheory.Pseudofunctor.ofPresheafMap m.hom ≫ U.v :
          (schemeStack (∐ A)).toSchPseudofunctor ⟶ X))
      (Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (W' k).left.v)) := by
  have hmhom : (AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom ≫ m.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (W' k).hom).hom :=
    congrArg (fun t => t.hom) (hm k)
  refine ⟨?_⟩
  have hι : schemeStackMap (Limits.Sigma.ι A k) =
      CategoryTheory.Pseudofunctor.ofPresheafMap
        (AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom :=
    HodgeAtoms.schemeStackMap_def _
  rw [hι]
  have hpt : m.hom.app (op (A k))
        ((AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom.app (op (A k)) (𝟙 (A k)))
      = (EtaleSiteHom.φ (W' k).hom).hom.app (op (A k))
        ((e k).inv.hom.app (op (A k)) (𝟙 (A k))) :=
    congrFun (congrArg (fun τ => τ.app (op (A k))) hmhom) (𝟙 (A k))
  refine (Pseudofunctor.yonedaEquiv X (A k)).fullyFaithfulFunctor.preimageIso ?_
  exact ((W' k).hom.α (op (A k)) ((e k).inv.hom.app (op (A k)) (𝟙 (A k))) ≪≫
    eqToIso (congrArg
      (fun z => (U.v.app ⟨op (A k)⟩).toFunctor.obj (ULift.up (Discrete.mk z))) hpt.symm)).symm

end HodgeAtoms.Stack
