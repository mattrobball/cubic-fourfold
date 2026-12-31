module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import all HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_two_fibre_product.maps
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.product_stack
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- The version for slice stacks given by their data. -/
private theorem ofSliceMap_restrict_isFiberwiseEquiv
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hH : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (sF : F.IsStack (Scheme.fppfTopology.over S)) (sH : H.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) H) (f : A.action ⟶ B.action)
    (hf : ∀ x, (f.app x).toFunctor.IsEquivalence) :
    (StackOver.ofSliceMap hF hH sF sH (A.restrict ▸ B.restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)).left.IsFiberwiseEquiv := by
  rcases A with ⟨a, ra⟩
  rcases B with ⟨b, rb⟩
  subst ra
  subst rb
  exact StackOver.ofSliceMap_isFiberwiseEquiv _ _ _ _ _ fun U => hf _

/-- An equivariant map which is an equivalence on every fibre of the action diagram is one on the
underlying stacks. -/
theorem coherentActionUnderlyingMap_isFiberwiseEquiv (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (f : A.action ⟶ B.action)
    (hf : ∀ x, (f.app x).toFunctor.IsEquivalence) :
    (coherentActionUnderlyingMap G X A Y B f).left.IsFiberwiseEquiv := by
  rw [coherentActionUnderlyingMap_eq]
  exact ofSliceMap_restrict_isFiberwiseEquiv G X.property.1 Y.property.1 X.property.2 Y.property.2 A B f hf

/-- The library's comparison of an action diagram with its restriction along the double opposite is
isomorphic to the one used for the projections of the equivariant 2-fibre product. -/
private theorem coherentActionDoubleUnitor_iso
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    Nonempty (coherentActionDoubleUnitor G A ≅
      ((CategoryTheory.Pseudofunctor.precompCompInv Cat.{u, u + 1}
        (CategoryTheory.opOp (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (CategoryTheory.unopUnop (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))).app A.action) ≫
      ((CategoryTheory.Pseudofunctor.precompIdHom Cat.{u, u + 1} (Grothendieck
        ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).app A.action)) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun V => Iso.refl _) fun {a b} m => ?_⟩
  apply Cat.Hom₂.ext
  ext x
  have h : ∀ {D : Type (u + 1)} [Category.{u} D] (z : D), (𝟙 z ≫ 𝟙 z) ≫ 𝟙 z ≫ 𝟙 z = 𝟙 z :=
    fun z => by simp only [Category.comp_id]
  exact (congrArg (𝟙 ((A.action.map m).toFunctor.obj x) ≫ ·)
    ((Pseudofunctor.StrongTrans.comp_naturality_hom_app
      ((CategoryTheory.Pseudofunctor.precompCompInv Cat.{u, u + 1}
        (CategoryTheory.opOp (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (CategoryTheory.unopUnop (Grothendieck
          ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))).app A.action)
      ((CategoryTheory.Pseudofunctor.precompIdHom Cat.{u, u + 1} (Grothendieck
        ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))).app A.action) m x).trans
      (h ((A.action.map m).toFunctor.obj x)))).trans
    (congrArg (𝟙 _ ≫ ·) ((A.action.map m).toFunctor.map_id x).symm)

/-- The projection of an action diagram equivalent to a 2-fibre product is, up to isomorphism, the
equivalence followed by the first projection of the 2-fibre product. -/
private theorem coherentActionFibreProjection_iso
    {F₀ F₁ F₂ F₃ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₀}
    {A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₁}
    {A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₂}
    {A₃ : CoherentGroupPresheafAction (yonedaGrp.obj G) F₃}
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (α : A₃.action ⟶ (coherentActionTwoFibreProductAction G f g).action) :
    Nonempty (α ≫ coherentActionTwoFibreProductFst G f g ≅
      coherentActionFibreProjection (yonedaGrp.obj G) f g α) := by
  unfold coherentActionFibreProjection coherentActionTwoFibreProductFst
  obtain ⟨i⟩ := coherentActionDoubleUnitor_iso G A₁
  exact ⟨Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ i)⟩

/-- For an action diagram equivalent to a 2-fibre product of equivariant maps, the square of
underlying stacks is 2-Cartesian. -/
theorem exists_isTwoCartesian_underlying_coherentActionFibreProjection
    {k : Type u} [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    (X₀ X₁ X₂ W : FppfSliceStack (Spec (CommRingCat.of k)))
    (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    (A₁ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₁.val)
    (A₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) X₂.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
    (f : A₁.action ⟶ A₀.action) (g : A₂.action ⟶ A₀.action)
    (α : A.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj G) f g)
    (hα : ∀ x, (α.app x).toFunctor.IsEquivalence) :
    ∃ q : StackInGroupoids.Hom (StackOver.ofSlice W.val W.property.1 W.property.2).X
        (StackOver.ofSlice X₂.val X₂.property.1 X₂.property.2).X,
      IsTwoCartesian
        (coherentActionUnderlyingMap G W A X₁ A₁
          (coherentActionFibreProjection (yonedaGrp.obj G) f g α)).left q
        (coherentActionUnderlyingMap G X₁ A₁ X₀ A₀ f).left
        (coherentActionUnderlyingMap G X₂ A₂ X₀ A₀ g).left := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  have hs := coherentActionTwoFibreProduct_isFppfSliceStack G X₀ X₁ X₂ A₀ A₁ A₂ f g
  let L : FppfSliceStack (Spec (CommRingCat.of k)) :=
    ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} (J.whiskerLeft f) (J.whiskerLeft g), hs⟩
  let B : CoherentGroupPresheafAction (yonedaGrp.obj G) L.val :=
    ⟨(coherentActionTwoFibreProductAction G f g).action,
      (coherentActionTwoFibreProductAction G f g).restrict.trans
        (singleObjSection_comp_coherentActionTwoFibreProduct_slice f g)⟩
  have hsq := coherentActionUnderlyingMap_twoFibreProduct_isTwoCartesian G
    X₀.property.1 X₁.property.1 X₂.property.1 X₀.property.2 X₁.property.2 X₂.property.2
    A₀ A₁ A₂ f g L.property.1 L.property.2 B.restrict
  let β : A.action ⟶ B.action := α
  obtain ⟨i⟩ := coherentActionFibreProjection_iso G f g β
  obtain ⟨j⟩ := coherentActionUnderlyingMap_comp_iso G W L X₁ A B A₁ β
    (coherentActionTwoFibreProductFst G f g) _ i
  exact ⟨_, isTwoCartesian_of_iso_top_bot j (Iso.refl _) (isTwoCartesian_vcomp_fiberwiseEquiv
    (coherentActionUnderlyingMap_isFiberwiseEquiv G W L A B β hα) hsq)⟩

end HodgeAtoms.Stack
