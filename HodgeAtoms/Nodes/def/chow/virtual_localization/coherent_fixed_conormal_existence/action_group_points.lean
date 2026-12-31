module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The group components of the points of the action products

The maps `(g₁, g₂, x) ↦ (g₁ g₂, x)`, `(g₁, g₂, x) ↦ (g₁, g₂ x)`, `(g₁, g₂, x) ↦ (g₂, x)` and
`x ↦ (1, x)` are read on the group component of a point over a test scheme. The components are
compared after restriction to one object over the test scheme.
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
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Grp (Over S)} (X : FppfSliceStack S) {V : Scheme.{u}}

/-- Points with group components `g₁`, `g₂` and `g₁ g₂`. -/
private theorem groupPoint_mul
    (x₁ x₂ x₃ : (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (p : (gSq (G := G.X)).toSchPseudofunctor.obj ⟨op V⟩)
    (h₁ : x₁.fst.down.as = p.fst.down.as) (h₂ : x₂.fst.down.as = p.snd.down.as)
    (h₃ : x₃.fst.down.as =
      (((groupSquareMultiplication G.X).app ⟨op V⟩).toFunctor.obj p).down.as)
    {b : Over S} (β₁ : b ⟶ x₁.snd.1.base) (β₂ : b ⟶ x₂.snd.1.base) (β₃ : b ⟶ x₃.snd.1.base)
    (hβ₁ : (Over.forget S).IsHomLift (𝟙 V) β₁) (hβ₂ : (Over.forget S).IsHomLift (𝟙 V) β₂)
    (hβ₃ : (Over.forget S).IsHomLift (𝟙 V) β₃) :
    (yonedaGrp.obj G).map β₃.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x₃) =
      (yonedaGrp.obj G).map β₁.op
          (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x₁) *
        (yonedaGrp.obj G).map β₂.op
          (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x₂) := by
  have hb : b.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β₁
  subst hb
  have e₁ := sliceExtensionActionGroupPoint_map_left X x₁ rfl β₁ hβ₁
  have e₂ := sliceExtensionActionGroupPoint_map_left X x₂ rfl β₂ hβ₂
  have e₃ := sliceExtensionActionGroupPoint_map_left X x₃ rfl β₃ hβ₃
  rw [eqToHom_refl, Category.id_comp] at e₁ e₂ e₃
  refine Over.OverMorphism.ext (e₃.trans (h₃.trans ?_))
  exact groupSquareMultiplication_point G.X ⟨op b.left⟩ p (a := b.hom)
    ((yonedaGrp.obj G).map β₁.op
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 _ x₁))
    ((yonedaGrp.obj G).map β₂.op
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 _ x₂)) (e₁.trans h₁) (e₂.trans h₂)

/-- Isomorphic points of a scheme are equal. -/
private theorem schemePoint_eq {K : StackInGroupoids.{u}} {T : Scheme.{u}}
    {a b : StackInGroupoids.Hom K (schemeStack T)} (e : Cell(K, schemeStack T; a, b))
    (z : K.toSchPseudofunctor.obj ⟨op V⟩) :
    ((a.app ⟨op V⟩).toFunctor.obj z).down.as = ((b.app ⟨op V⟩).toFunctor.obj z).down.as :=
  Discrete.eq_of_hom ((e.hom.as.app ⟨op V⟩).toNatTrans.app z)

/-- The multiplication map of the trivial action is the multiplication of the group. -/
private theorem trivialAction_mulStack :
    (trivialDmStackGroupAction G X).mulStack = groupSquareMultiplication G.X := rfl

/-- The group component of `(g₁ g₂, x)` is the product of the components of `(g₁, g₂ x)` and
`(g₂, x)`. Here `(g₁, g₂ x)` is the value of any map whose group component is `g₁`. -/
theorem actionGroupPoint_mul
    (bX : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase X).toBase)
      (groupSchemeActionProduct G.X (OnBase X)).X)
    (e : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, schemeStack G.X.left;
      bX.vcomp (actFst (S := S) (G := G.X) (OnBase X).toBase),
      (tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (gSqFst (S := S) (G := G.X))))
    (z : (tripDom (S := S) (G := G.X) (OnBase X).toBase).toSchPseudofunctor.obj ⟨op V⟩)
    {b : Over S} (β₁ : b ⟶ ((bX.app ⟨op V⟩).toFunctor.obj z).snd.1.base)
    (β₂ : b ⟶ (((trivialDmStackGroupAction G X).faceDrop.app ⟨op V⟩).toFunctor.obj z).snd.1.base)
    (β₃ : b ⟶ (((trivialDmStackGroupAction G X).mulWhisker.app ⟨op V⟩).toFunctor.obj z).snd.1.base)
    (hβ₁ : (Over.forget S).IsHomLift (𝟙 V) β₁) (hβ₂ : (Over.forget S).IsHomLift (𝟙 V) β₂)
    (hβ₃ : (Over.forget S).IsHomLift (𝟙 V) β₃) :
    (yonedaGrp.obj G).map β₃.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
        (((trivialDmStackGroupAction G X).mulWhisker.app ⟨op V⟩).toFunctor.obj z)) =
      (yonedaGrp.obj G).map β₁.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
          ((bX.app ⟨op V⟩).toFunctor.obj z)) *
        (yonedaGrp.obj G).map β₂.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
          (((trivialDmStackGroupAction G X).faceDrop.app ⟨op V⟩).toFunctor.obj z)) :=
  groupPoint_mul X _ _ _
    (((tripFst (S := S) (G := G.X) (OnBase X).toBase).app ⟨op V⟩).toFunctor.obj z)
    (schemePoint_eq e z)
    (schemePoint_eq (eqToIso (trivialDmStackGroupAction G X).faceDrop_fst) z)
    ((schemePoint_eq (eqToIso (trivialDmStackGroupAction G X).mulWhisker_fst) z).trans
      (schemePoint_eq (eqToIso (congrArg (fun k => (tripFst (S := S) (G := G.X)
        (OnBase X).toBase).vcomp k) (trivialAction_mulStack (G := G) X))) z))
    β₁ β₂ β₃ hβ₁ hβ₂ hβ₃

/-- The group component of `(1, x)` is trivial. -/
theorem actionGroupPoint_unit (y : (OnBase X).X.toSchPseudofunctor.obj ⟨op V⟩) {b : Over S}
    (β : b ⟶ (((trivialDmStackGroupAction G X).unitMap.app ⟨op V⟩).toFunctor.obj y).snd.1.base)
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    (yonedaGrp.obj G).map β.op (sliceExtensionActionGroupPoint X.property.1 X.property.2 V
      (((trivialDmStackGroupAction G X).unitMap.app ⟨op V⟩).toFunctor.obj y)) = 1 := by
  have hb : b.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β
  subst hb
  have e := sliceExtensionActionGroupPoint_map_left X _ rfl β hβ
  rw [eqToHom_refl, Category.id_comp] at e
  have h := schemePoint_eq (eqToIso (trivialDmStackGroupAction G X).unitMap_fst) y
  have h' : (((OnBase X).toBase.app ⟨op b.left⟩).toFunctor.obj y).down.as = b.hom := by
    have hw := Over.w (show b ⟶ G.X from (yonedaGrp.obj G).map β.op
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 _
        (((trivialDmStackGroupAction G X).unitMap.app ⟨op b.left⟩).toFunctor.obj y)))
    rw [e.trans h] at hw
    refine Eq.trans ?_ hw
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (fun k => _ ≫ k) (Over.w (η[G.X]))).trans (Category.comp_id _)).symm
  refine Over.OverMorphism.ext (e.trans (h.trans ?_))
  exact congrArg (fun k => k ≫ (η[G.X]).left) h'

end HodgeAtoms
