module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.sch_points
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The arrows from the translates, on the points of a chart
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms


universe u v₁ u₁ w w'

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

/-- The point of the total category over `S` given by a point of a map into a slice extension. -/
local notation "PT(" a ", " p ")" =>
  (Pseudofunctor.CoGrothendieck.map a ⋙ sliceExtensionTotalComparison _).obj p

/-- The translation at a point `(g, x)` of the action product has the vertical label `g`. -/
theorem coherentActionTranslation_hasVerticalLabel_of_fst {S : Scheme.{u}} (G : Grp (Over S))
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    (T : Over S) (g : T ⟶ G.X)
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj
      ⟨op T.left⟩) (hz : z.fst.down.as = g.left) :
    HasVerticalLabel T.left (b := T) (show (yonedaGrp.obj G).obj (op T) from g)
      ((coherentActionTranslation hG hS).hom.app ⟨T.left, z⟩) := by
  have hb : z.snd.1.base.left = T.left := z.snd.2
  have hid : (Over.forget S).IsHomLift (𝟙 T.left) (𝟙 z.snd.1.base) :=
    IsHomLift.id (p := Over.forget S) hb
  have hleft := sliceExtensionActionGroupPoint_map_left (G := G)
    (X := (⟨_, hG, hS⟩ : FppfSliceStack S)) z hb (𝟙 z.snd.1.base) hid
  have hone : (yonedaGrp.obj G).map (𝟙 z.snd.1.base).op
      (sliceExtensionActionGroupPoint hG hS T.left z) =
      sliceExtensionActionGroupPoint hG hS T.left z :=
    congrArg (fun k => k (sliceExtensionActionGroupPoint hG hS T.left z))
      (congrArg GrpCat.Hom.hom ((yonedaGrp.obj G).map_id (op z.snd.1.base)))
  rw [hz] at hleft
  replace hleft := (congrArg (fun k : z.snd.1.base ⟶ G.X => k.left) hone).symm.trans hleft
  have hw : eqToHom hb ≫ T.hom = z.snd.1.base.hom := by
    have h := Over.w (show z.snd.1.base ⟶ G.X from sliceExtensionActionGroupPoint hG hS T.left z)
    rw [hleft, Category.assoc, Over.w g] at h
    exact h
  exact HasVerticalLabel.of_map (b := T) (b' := z.snd.1.base)
    (Over.homMk (eqToHom hb) hw : z.snd.1.base ⟶ T)
    (IsHomLift.of_fac' (Over.forget S) (𝟙 T.left) _ hb rfl (by simp))
    (g := show (yonedaGrp.obj G).obj (op T) from g)
    (Over.OverMorphism.ext hleft)
    (coherentActionTranslation_hasVerticalLabel hG hS T.left z)

/-- An arrow of a total category over a slice which lies over an identity has a vertical base. -/
theorem isHomLift_base_of_total {C : Type u₁} [Category.{v₁} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} {x y : F.CoGrothendieck} (f : x ⟶ y) (V : C)
    (h : (CoGrothendieck.forget F ⋙ Over.forget S).IsHomLift (𝟙 V) f) :
    (Over.forget S).IsHomLift (𝟙 V) f.base :=
  IsHomLift.of_fac' (Over.forget S) (𝟙 V) f.base
    (IsHomLift.domain_eq (CoGrothendieck.forget F ⋙ Over.forget S) (𝟙 V) f)
    (IsHomLift.codomain_eq (CoGrothendieck.forget F ⋙ Over.forget S) (𝟙 V) f)
    (IsHomLift.fac' (CoGrothendieck.forget F ⋙ Over.forget S) (𝟙 V) f)

/-- On total categories, the arrow of a two-cell between maps into a slice extension has a
vertical base. -/
theorem sliceExtensionCellArrow_vertical {C : Type u₁} [Category.{v₁} C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : X ⟶ sliceExtension Z}
    (cell : a ≅ b) (V : C) (x : X.obj ⟨op V⟩) :
    (Over.forget S).IsHomLift (𝟙 V) ((sliceExtensionTotalComparison Z).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) V).map
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app x))).base := by
  refine (congrArg (fun k => (Over.forget S).IsHomLift (𝟙 V) k.base)
    (sliceExtensionTotalComparison_map_vertical Z
      ((cell.hom.as.app ⟨op V⟩).toNatTrans.app x))).mpr ?_
  exact isHomLift_base_of_total ((cell.hom.as.app ⟨op V⟩).toNatTrans.app x).1 V
    ((cell.hom.as.app ⟨op V⟩).toNatTrans.app x).2

/-- Let `T` compare `act` with `proj` on total categories. After a map `Φ` whose composite with
`proj` is `b`, it compares `Φ ≫ act` with `b`, and the new arrows have every property of the old
ones which is stable under composition with arrows of vertical base. -/
theorem exists_translation_composite {C : Type u₁} [Category.{v₁} C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {X Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {E : Type*} [Category* E] (I : Z.CoGrothendieck ⥤ E) (act proj : Y ⟶ sliceExtension Z)
    (τ : totalAfter I act ≅ totalAfter I proj) (Φ : X ⟶ Y) {b : X ⟶ sliceExtension Z}
    (cell : Φ ≫ proj ≅ b) :
    ∃ θ : totalAfter I (Φ ≫ act) ≅ totalAfter I b,
      ∀ (V : C) (k : X.obj ⟨op V⟩) (P : ∀ x y : Z.CoGrothendieck, (I.obj x ⟶ I.obj y) → Prop),
        (∀ (x y z : Z.CoGrothendieck) (φ : I.obj x ⟶ I.obj y) (f : y ⟶ z),
          (Over.forget S).IsHomLift (𝟙 V) f.base → P x y φ → P x z (φ ≫ I.map f)) →
        P (PT(act, ⟨V, (Φ.app ⟨op V⟩).toFunctor.obj k⟩))
            (PT(proj, ⟨V, (Φ.app ⟨op V⟩).toFunctor.obj k⟩))
            (τ.hom.app ⟨V, (Φ.app ⟨op V⟩).toFunctor.obj k⟩) →
          P (PT(Φ ≫ act, ⟨V, k⟩)) (PT(b, ⟨V, k⟩)) (θ.hom.app ⟨V, k⟩) := by
  refine Exists.elim (exists_natIso_totalAfter_comp I Φ act) fun θ₁ hθ₁ => ?_
  refine Exists.elim (exists_natIso_totalAfter_comp I Φ proj) fun θ₃ hθ₃ => ?_
  refine Exists.elim (exists_natIso_cellTotal I cell) fun θ₄ hθ₄ => ?_
  refine ⟨θ₁ ≪≫ Functor.isoWhiskerLeft (CoGrothendieck.map Φ) τ ≪≫ θ₃.symm ≪≫ θ₄,
    fun V k P hP hφ => ?_⟩
  have h₃ : θ₃.inv.app ⟨V, k⟩ = 𝟙 _ := by
    have h := θ₃.hom_inv_id_app ⟨V, k⟩
    rw [hθ₃] at h
    exact (Category.id_comp _).symm.trans h
  change P (PT(Φ ≫ act, ⟨V, k⟩)) (PT(b, ⟨V, k⟩)) (θ₁.hom.app _ ≫
    τ.hom.app ⟨V, (Φ.app ⟨op V⟩).toFunctor.obj k⟩ ≫ θ₃.inv.app ⟨V, k⟩ ≫ θ₄.hom.app ⟨V, k⟩)
  rw [hθ₁, h₃]
  erw [Category.id_comp, Category.id_comp]
  rw [hθ₄ V k, cellTotal_eq_map_ι]
  exact hP _ _ _ _ _ (sliceExtensionCellArrow_vertical cell V k) hφ

-- Without this, each composite with the action map unfolds the slice extension.
attribute [local irreducible] HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension in
/-- For a coherent action and points `(g, x)` of the product of the group and the stack given by a
map from a scheme, the arrows with label `g` from `g · x` to `x` form a natural isomorphism from the
functor of the translate to the functor of the point `x`. -/
theorem exists_point_translation {S : Scheme.{u}} (G : Grp (Over S))
    {B : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
      (Scheme.fppfTopology.over S))
    {N : Scheme.{u}} (a : (schemeStack N).toSchPseudofunctor ⟶
      sliceExtension ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B))
    (Q : Over S) (g : Q ⟶ G.X)
    (s : (schemeStack Q.left).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor)
    (Φ : (schemeStack Q.left).toSchPseudofunctor ⟶
      (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor)
    (cell : Φ ≫ groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS) ≅ s ≫ a)
    (hΦ : ∀ (V : Scheme.{u}) (t : V ⟶ Q.left),
      ((Φ.app ⟨op V⟩).toFunctor.obj (mapObj t)).fst.down.as = t ≫ g.left) :
    ∃ θ : totalAfter (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor)
          (Φ ≫ coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ≅
        totalAfter (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor) (s ≫ a),
      ∀ (T : Over S) (t : T ⟶ Q),
        HasVerticalLabel T.left (b := T) (show (yonedaGrp.obj G).obj (op T) from t ≫ g)
          (θ.hom.app ⟨T.left, mapObj t.left⟩) := by
  refine Exists.elim (exists_translation_composite
    (labelledTotalInclusion B (yonedaGrp.obj G).singleObjSection.toFunctor)
    (coherentActionSliceMorphism hG hS ⟨B, rfl⟩)
    (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS))
    (coherentActionTranslation hG hS) Φ (b := s ≫ a) cell) fun θ hθ => ?_
  refine ⟨θ, fun T t => ?_⟩
  with_unfolding_all
  exact hθ T.left (mapObj t.left)
    (fun x y φ => HasVerticalLabel T.left (b := T)
      (show (yonedaGrp.obj G).obj (op T) from t ≫ g) (x := x) (y := y) φ)
    (fun _ _ _ _ f hf h => h.comp_map f hf)
    (coherentActionTranslation_hasVerticalLabel_of_fst G hG hS T (t ≫ g)
      ((Φ.app ⟨op T.left⟩).toFunctor.obj (mapObj t.left)) (hΦ T.left t.left))

end HodgeAtoms
