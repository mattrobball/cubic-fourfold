module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_pasting
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_fibres
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.inverse_cell
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# The shear map of a coherent action is an equivalence

For a coherent action of a group scheme on a stack over `S`, the map `(g, x) ↦ (g, g x)` is an
equivalence on every fibre. The inverse is `(g, x) ↦ (g, g⁻¹ x)`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

section Maps

variable {S : Scheme.{u}} (G : Grp (Over S)) (X : StackOver S)

/-- The map `(g, x) ↦ (g⁻¹, x)` of the action product. -/
private theorem exists_inverse_map :
    ∃ inv : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X
        (groupSchemeActionProduct G.X X).X,
      Nonempty (Cell((groupSchemeActionProduct G.X X).X, X.X;
        inv.vcomp (groupSchemeActionProjectionPseudofunctor G.X X),
        groupSchemeActionProjectionPseudofunctor G.X X)) ∧
      ∀ (V : Scheme.{u})
        (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
        ((inv.app ⟨op V⟩).toFunctor.obj z).fst.down.as = z.fst.down.as ≫ (ι[G.X]).left := by
  have h : (schemeStackMap (ι[G.X]).left).vcomp (groupToBase (G := G.X)) =
      groupToBase (G := G.X) :=
    (schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap (Over.w ι[G.X]))
  let θ : Cell((groupSchemeActionProduct G.X X).X, schemeStack S;
      ((actFst (G := G.X) X.toBase).vcomp (schemeStackMap (ι[G.X]).left)).vcomp
        (groupToBase (G := G.X)),
      (groupSchemeActionProjectionPseudofunctor G.X X).vcomp X.toBase) :=
    Bicategory.associator (B := SchPseudofunctor.{u}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (actFst (G := G.X) X.toBase)
        (eqToIso h) ≪≫
      twoFibreProductComm.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase
  exact ⟨twoFibreProductLift.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase _ _ θ,
    ⟨twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase _ _ θ⟩,
    fun V z => rfl⟩

/-- The map `(g, x) ↦ (g, g⁻¹ x)` of the action product. -/
private theorem exists_inverse_shear_map
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (inv : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X
      (groupSchemeActionProduct G.X X).X)
    (ηi : Cell((groupSchemeActionProduct G.X X).X, X.X;
      inv.vcomp (groupSchemeActionProjectionPseudofunctor G.X X),
      groupSchemeActionProjectionPseudofunctor G.X X)) :
    ∃ N : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X
        (groupSchemeActionProduct G.X X).X,
      Nonempty (Cell((groupSchemeActionProduct G.X X).X, X.X;
        N.vcomp (groupSchemeActionProjectionPseudofunctor G.X X), inv.vcomp act)) ∧
      ∀ (V : Scheme.{u})
        (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨op V⟩),
        ((N.app ⟨op V⟩).toFunctor.obj z).fst.down.as = z.fst.down.as := by
  have h : act.vcomp X.toBase =
      (groupSchemeActionProjectionPseudofunctor G.X X).vcomp X.toBase := hOver
  let θ : Cell((groupSchemeActionProduct G.X X).X, schemeStack S;
      (actFst (G := G.X) X.toBase).vcomp (groupToBase (G := G.X)),
      (inv.vcomp act).vcomp X.toBase) :=
    twoFibreProductComm.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ηi X.toBase).symm ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) inv (eqToIso h.symm) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) inv act X.toBase).symm
  exact ⟨twoFibreProductLift.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase _ _ θ,
    ⟨twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} (groupToBase (G := G.X)) X.toBase _ _ θ⟩,
    fun V z => rfl⟩

end Maps

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- Points whose group components are inverse to each other have labels with product one. -/
private theorem groupPoint_mul_inv (X : FppfSliceStack S) {V : Scheme.{u}}
    (x₁ x₂ : (groupSchemeActionProduct G.X (StackOver.ofSlice X.val X.property.1
      X.property.2)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (h : x₂.fst.down.as = x₁.fst.down.as ≫ (ι[G.X]).left)
    {b : Over S} (β₁ : b ⟶ x₁.snd.1.base) (β₂ : b ⟶ x₂.snd.1.base)
    (hβ₁ : (Over.forget S).IsHomLift (𝟙 V) β₁) (hβ₂ : (Over.forget S).IsHomLift (𝟙 V) β₂) :
    (yonedaGrp.obj G).map β₁.op
        (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x₁) *
      (yonedaGrp.obj G).map β₂.op
        (sliceExtensionActionGroupPoint X.property.1 X.property.2 V x₂) = 1 := by
  have hb : b.left = V := IsHomLift.domain_eq (Over.forget S) (𝟙 V) β₁
  subst hb
  have e₁ := sliceExtensionActionGroupPoint_map_left X x₁ rfl β₁ hβ₁
  have e₂ := sliceExtensionActionGroupPoint_map_left X x₂ rfl β₂ hβ₂
  rw [eqToHom_refl, Category.id_comp] at e₁ e₂
  have h' : (show b ⟶ G.X from (yonedaGrp.obj G).map β₂.op
        (sliceExtensionActionGroupPoint X.property.1 X.property.2 _ x₂)) =
      (show b ⟶ G.X from (yonedaGrp.obj G).map β₁.op
        (sliceExtensionActionGroupPoint X.property.1 X.property.2 _ x₁)) ≫ ι[G.X] :=
    Over.OverMorphism.ext
      (e₂.trans (h.trans (congrArg (fun k => k ≫ (ι[G.X]).left) e₁.symm)))
  exact (congrArg (fun k => (yonedaGrp.obj G).map β₁.op
    (sliceExtensionActionGroupPoint X.property.1 X.property.2 _ x₁) * k) h').trans
    (mul_inv_cancel _)

/-- The shear functor of the action map built from a pseudofunctor on labelled arrows. -/
private theorem shear_isEquivalence_aux
    {A : LocallyDiscrete
      (Grothendieck (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).obj ⟨U⟩))
    (hSX : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).IsStack
      (Scheme.fppfTopology.over S))
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X
      (StackOver.ofSlice _ hGX hSX).X)
    (hact : act = coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (StackOver.ofSlice _ hGX hSX).toBase =
      (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).toBase)
    (b : Scheme.{u}ᵒᵖ) : (actionShearFunctor act hOver b).IsEquivalence := by
  obtain ⟨inv, ⟨ηi⟩, hi⟩ := exists_inverse_map G (StackOver.ofSlice _ hGX hSX)
  obtain ⟨N, ⟨ηN⟩, hN⟩ :=
    exists_inverse_shear_map G (StackOver.ofSlice _ hGX hSX) act hOver inv ηi
  subst hact
  obtain ⟨ηc⟩ := exists_inverse_cell (coherentActionTranslation hGX hSX)
    (fun V z => sliceExtensionActionGroupPoint hGX hSX V z)
    (coherentActionTranslation_hasVerticalLabel hGX hSX) (bX := N) (rX := inv) ηi ηN
    (fun V x b β₁ β₂ hβ₁ hβ₂ => groupPoint_mul_inv ⟨_, hGX, hSX⟩ _ _
      ((hi V x).trans (congrArg (fun k => k ≫ (ι[G.X]).left) (hN V x).symm)) β₁ β₂ hβ₁ hβ₂)
  exact actionShear_isEquivalence_of_cells _ hOver inv N ηi hi ηN hN ηc b

/-- The shear functor of a coherent action on a slice stack given by its three parts. -/
private theorem shear_isEquivalence_of_slice
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (b : Scheme.{u}ᵒᵖ) :
    (actionShearFunctor (coherentActionMorphism (X := ⟨F, hG, hS⟩) A).left
      (coherentActionMorphism (X := ⟨F, hG, hS⟩) A).w b).IsEquivalence := by
  obtain ⟨A, hA⟩ := A
  subst hA
  exact shear_isEquivalence_aux hG hS _
    (coherentActionMorphism_left (X := ⟨_, hG, hS⟩) ⟨A, rfl⟩) _ b

/-- For a coherent action of a group scheme on a stack over `S`, the shear functor
`(g, x) ↦ (g, g x)` is an equivalence on every fibre. -/
theorem coherentActionShear_isEquivalence {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (b : Scheme.{u}ᵒᵖ) :
    (actionShearFunctor (coherentActionMorphism A).left
      (coherentActionMorphism A).w b).IsEquivalence := by
  obtain ⟨F, hG, hS⟩ := X
  exact shear_isEquivalence_of_slice hG hS A b

end HodgeAtoms
