module

public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The group component of a point along a homomorphism of groups
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor

variable {S : Scheme.{u}}

/-- The group component of `(ρ(g), x)` is the image under `ρ` of that of `(g, x)`. -/
theorem sliceExtensionActionGroupPoint_changeGroup {G T : Grp (Over S)} (ρ : G ⟶ T)
    (X : FppfSliceStack S) {V : Scheme.{u}}
    (z : (groupSchemeActionProduct G.X
      (StackOver.ofSlice X.val X.property.1 X.property.2)).X.toSchPseudofunctor.obj ⟨op V⟩)
    {b : Over S} (β : b ⟶ z.snd.1.base)
    (β' : b ⟶ (((groupSchemeActionProductChangeGroup ρ.hom.hom
      (StackOver.ofSlice X.val X.property.1 X.property.2)).app ⟨op V⟩).toFunctor.obj z).snd.1.base)
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) (hβ' : (Over.forget S).IsHomLift (𝟙 V) β') :
    (yonedaGrp.obj T).map β.op ((yonedaGrp.map ρ).app (op z.snd.1.base)
        (sliceExtensionActionGroupPoint X.property.1 X.property.2 V z)) =
      (yonedaGrp.obj T).map β'.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
        (((groupSchemeActionProductChangeGroup ρ.hom.hom
          (StackOver.ofSlice X.val X.property.1 X.property.2)).app ⟨op V⟩).toFunctor.obj z)) := by
  have hb : b.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β
  have h₁ := sliceExtensionActionGroupPoint_map_left X z hb β hβ
  have h₂ := sliceExtensionActionGroupPoint_map_left X (((groupSchemeActionProductChangeGroup
    ρ.hom.hom (StackOver.ofSlice X.val X.property.1 X.property.2)).app ⟨op V⟩).toFunctor.obj z)
      hb β' hβ'
  have h₃ : ((((groupSchemeActionProductChangeGroup ρ.hom.hom
      (StackOver.ofSlice X.val X.property.1 X.property.2)).app ⟨op V⟩).toFunctor.obj z).fst).down.as =
        z.fst.down.as ≫ ρ.hom.hom.left :=
    congrArg (fun k => ((k.app ⟨op V⟩).toFunctor.obj z).down.as)
      (groupSchemeActionProductChangeGroup_fst ρ.hom.hom
        (StackOver.ofSlice X.val X.property.1 X.property.2))
  refine Over.OverMorphism.ext ?_
  refine Eq.trans ?_ (h₂.trans (congrArg (fun k => eqToHom hb ≫ k) h₃)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun k => k ≫ ρ.hom.hom.left) h₁)
  exact (Category.assoc β.left _ ρ.hom.hom.left).symm


end HodgeAtoms
