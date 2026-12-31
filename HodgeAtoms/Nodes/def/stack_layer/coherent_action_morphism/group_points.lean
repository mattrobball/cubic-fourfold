module

public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections

/-!
# The group component of a point of an action product

The group component of a point `(g, x)` is compared with that of `(g, i x)` for a map `i` of stacks.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {S : Scheme.{u}} {G : Grp (Over S)} (X : FppfSliceStack S) {V : Scheme.{u}}

/-- The group component of a point, restricted along an arrow over the identity of the test
scheme. -/
theorem sliceExtensionActionGroupPoint_map_left
    (x : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩) {b : Over S}
    (hb : b.left = V) (β : b ⟶ x.snd.1.base) (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    (show b ⟶ G.X from (yonedaGrp.obj G).map β.op
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x)).left =
      eqToHom hb ≫ x.fst.down.as := by
  have h : β.left = eqToHom hb ≫ 𝟙 V ≫ eqToHom x.snd.2.symm :=
    IsHomLift.fac' (Over.forget S) (𝟙 V) β
  change β.left ≫ (eqToHom x.snd.2 ≫ x.fst.down.as) = _
  rw [h]
  simp

variable {X} {Y : FppfSliceStack S} (i : StackOver.Hom (OnBase Y) (OnBase X))

/-- The product map keeps the group component. -/
private theorem productMap_fst
    (z : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    ((((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z).fst).down.as =
      z.fst.down.as :=
  congrArg (fun k => ((k.app ⟨op V⟩).toFunctor.obj z).down.as)
    (groupSchemeActionProductMap_projections G.X i).1

/-- The group components of `(g, x)` and `(g, i x)` agree over any object over the test scheme. -/
theorem sliceExtensionActionGroupPoint_productMap
    (z : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor.obj ⟨op V⟩)
    {b : Over S} (β : b ⟶ z.snd.1.base)
    (β' : b ⟶ (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z).snd.1.base)
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) (hβ' : (Over.forget S).IsHomLift (𝟙 V) β') :
    (yonedaGrp.obj G).map β.op
        (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V z) =
      (yonedaGrp.obj G).map β'.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
        (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z)) := by
  have hb : b.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β
  refine Over.OverMorphism.ext ?_
  refine (sliceExtensionActionGroupPoint_map_left Y z hb β hβ).trans ?_
  refine Eq.trans ?_ (sliceExtensionActionGroupPoint_map_left X _ hb β' hβ').symm
  exact congrArg (fun k => eqToHom hb ≫ k) (productMap_fst i z).symm

private theorem hom_heq {a a' : Over S} (h : a = a') {t t' : V ⟶ G.X.left} (ht : t = t')
    (ha : a.left = V) (ha' : a'.left = V) (f : a ⟶ G.X) (f' : a' ⟶ G.X)
    (hf : f.left = eqToHom ha ≫ t) (hf' : f'.left = eqToHom ha' ≫ t') : HEq f f' := by
  subst h
  subst ht
  exact heq_of_eq (Over.OverMorphism.ext (hf.trans hf'.symm))

/-- If `x` and `i x` lie over the same object of the slice, the group components of `(g, x)` and
`(g, i x)` are equal. -/
theorem sliceExtensionActionGroupPoint_productMap_heq
    (z : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (h : (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z).snd.1.base =
      z.snd.1.base) :
    HEq (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
        (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z))
      (sliceExtensionActionGroupPoint (T := G) Y.property.1 Y.property.2 V z) :=
  hom_heq h (productMap_fst i z)
    (((groupSchemeActionProductMap G.X i).left.app ⟨op V⟩).toFunctor.obj z).snd.2 z.snd.2 _ _
    rfl rfl

end HodgeAtoms
