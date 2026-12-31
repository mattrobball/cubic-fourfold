module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.total_pasting
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api

/-!
# Fixing cells along a map of action products

Two fixing cells for the same group labels, over maps which commute with the projections, are carried
to each other by the cell which compares the action maps.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor

variable {S : Scheme.{u}}

/-- An equality of pastings along `q` may be followed by a comparison `θ` of the action maps. -/
theorem restrictCellThen_of_restrictCell {𝔇 : Type*} [Bicategory 𝔇] {F X W₁ W₂ U₁ U₂ : 𝔇}
    {i : F ⟶ X} {g₁ : W₁ ⟶ F} {g₂ : W₂ ⟶ F} {p : W₁ ⟶ W₂} {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂}
    {q : U₁ ⟶ U₂} {a₁ : U₁ ⟶ X} {a₂ aS : U₂ ⟶ X} (fix₁ : g₁ ≫ i ≅ j₁ ≫ a₁)
    (fix₂ : g₂ ≫ i ≅ j₂ ≫ a₂) (w : a₁ ≅ q ≫ a₂) (c : p ≫ j₂ ≅ j₁ ≫ q)
    (ε : g₁ ≫ i ≅ (p ≫ g₂) ≫ i)
    (h : fix₁ ≪≫ Bicategory.whiskerLeftIso j₁ w =
      (ε ≪≫ restrictCell p j₂ fix₂) ≪≫ Bicategory.whiskerRightIso c a₂ ≪≫
        Bicategory.associator j₁ q a₂) (θ : a₂ ≅ aS) :
    fix₁ ≪≫ Bicategory.whiskerLeftIso j₁ (w ≪≫ Bicategory.whiskerLeftIso q θ) =
      (ε ≪≫ restrictCellThen p j₂ fix₂ θ) ≪≫ Bicategory.whiskerRightIso c aS ≪≫
        Bicategory.associator j₁ q aS := by
  have h' := congrArg Iso.hom h
  apply Iso.ext
  have h₂ : (fix₁.hom ≫ j₁ ◁ w.hom) ≫ j₁ ◁ q ◁ θ.hom =
      (((ε.hom ≫ (restrictCell p j₂ fix₂).hom) ≫ c.hom ▷ a₂ ≫ (α_ j₁ q a₂).hom)) ≫
        j₁ ◁ q ◁ θ.hom := congrArg (fun k => k ≫ j₁ ◁ q ◁ θ.hom) h'
  have h₃ : c.hom ▷ a₂ ≫ (α_ j₁ q a₂).hom ≫ j₁ ◁ q ◁ θ.hom =
      (p ≫ j₂) ◁ θ.hom ≫ c.hom ▷ aS ≫ (α_ j₁ q aS).hom := by
    rw [← Bicategory.associator_naturality_right, Bicategory.whisker_exchange_assoc]
  change fix₁.hom ≫ j₁ ◁ (w.hom ≫ q ◁ θ.hom) =
    (ε.hom ≫ (restrictCell p j₂ fix₂).hom ≫ (p ≫ j₂) ◁ θ.hom) ≫ c.hom ▷ aS ≫ (α_ j₁ q aS).hom
  rw [Bicategory.whiskerLeft_comp, ← Category.assoc, h₂]
  simp only [Category.assoc, h₃]

/-- Two fixing cells for the labels of one group, over maps `p` and `q` of the action products which
commute with the projections and are compared by a cell `c`. If the automorphisms of the source agree
along `p`, the cell `w` which carries the translations of the target into each other along `q`
carries one fixing cell to the other. -/
theorem fixingCell_eq_restrictCell {T : Grp (Over S)}
    {B B' : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} (α : B ⟶ B')
    {i : sliceExtension ((J T).toPseudofunctor.comp B) ⟶
      sliceExtension ((J T).toPseudofunctor.comp B')}
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    {W₁ W₂ U₁ U₂ : SchPseudofunctor.{u}}
    {b₁ g₁ : W₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {b₂ g₂ : W₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {a₁ f₁ : U₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B')}
    {a₂ f₂ : U₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B')}
    {j₁ : W₁ ⟶ U₁} {j₂ : W₂ ⟶ U₂} (H₁ : g₁ ≫ i = j₁ ≫ f₁) (H₂ : g₂ ≫ i = j₂ ≫ f₂)
    (s₁ : totalAfter (labelledTotalInclusion B (J T)) b₁ ≅
      totalAfter (labelledTotalInclusion B (J T)) g₁)
    (s₂ : totalAfter (labelledTotalInclusion B (J T)) b₂ ≅
      totalAfter (labelledTotalInclusion B (J T)) g₂)
    (t₁ : totalAfter (labelledTotalInclusion B' (J T)) a₁ ≅
      totalAfter (labelledTotalInclusion B' (J T)) f₁)
    (t₂ : totalAfter (labelledTotalInclusion B' (J T)) a₂ ≅
      totalAfter (labelledTotalInclusion B' (J T)) f₂)
    (c₁ : g₁ ≅ b₁) (c₂ : g₂ ≅ b₂) (cell₁ : b₁ ≫ i ≅ j₁ ≫ a₁) (cell₂ : b₂ ≫ i ≅ j₂ ≫ a₂)
    (h₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e (eqToIso H₁) s₁ t₁ cell₁ V z)
    (h₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e (eqToIso H₂) s₂ t₂ cell₂ V z)
    (p : W₁ ⟶ W₂) (hp : g₁ = p ≫ g₂)
    (hφ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
      fixingArrow s₁ c₁ V z ≫ cellTotal (labelledTotalInclusion B (J T)) (eqToIso hp) V z =
        cellTotal (labelledTotalInclusion B (J T)) (eqToIso hp) V z ≫
          fixingArrow s₂ c₂ V ((p.app ⟨op V⟩).toFunctor.obj z))
    (q : U₁ ⟶ U₂) (hq : f₁ = q ≫ f₂) (w : a₁ ≅ q ≫ a₂)
    (hw : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' (J T)) w V z ≫
          t₂.hom.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj z⟩ =
        t₁.hom.app ⟨V, z⟩ ≫ cellTotal (labelledTotalInclusion B' (J T)) (eqToIso hq) V z)
    (c : p ≫ j₂ ≅ j₁ ≫ q)
    (hc : eqToIso H₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ (eqToIso hq) =
      (eqToIso (congrArg (fun k => k ≫ i) hp) ≪≫
          restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂ (eqToIso H₂)) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c f₂ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q f₂) :
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₁ i ≪≫ cell₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j₁ w =
      (eqToIso (congrArg (fun k => k ≫ i) hp) ≪≫
          restrictCell (𝔇 := SchPseudofunctor.{u}) p j₂
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₂ i ≪≫ cell₂)) ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c a₂ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j₁ q a₂ := by
  subst hp hq
  have hid : ∀ (V : Scheme.{u}) (y : U₁.obj ⟨op V⟩), cellTotal (labelledTotalInclusion B' (J T))
      (eqToIso (Eq.refl (q ≫ f₂))) V y = 𝟙 _ := fun V y => (labelledTotalInclusion B' (J T)).map_id _
  have hidB : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩), cellTotal (labelledTotalInclusion B (J T))
      (eqToIso (Eq.refl (p ≫ g₂))) V z = 𝟙 _ := fun V z => (labelledTotalInclusion B (J T)).map_id _
  have hC : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩), fixingArrow s₁ c₁ V z =
      fixingArrow s₂ c₂ V ((p.app ⟨op V⟩).toFunctor.obj z) := fun V z =>
    (((congrArg (fun k => _ ≫ k) (hidB V z)).trans (Category.comp_id _)).symm.trans (hφ V z)).trans
      ((congrArg (fun k => k ≫ _) (hidB V z)).trans (Category.id_comp _))
  exact cell_eq_restrictCell_of_total (labelledTotalInclusion B' (J T)) (eqToIso H₁) (eqToIso H₂)
    t₁.hom t₂ _ _ (fun V z => conjugateArrow α e (fixingArrow s₁ c₁ V z))
    (fun V z => conjugateArrow α e (fixingArrow s₂ c₂ V z))
    (fun V z => fixingCell_comp α e (eqToIso H₁) s₁ t₁ c₁ cell₁ h₁ V z)
    (fun V z => fixingCell_comp α e (eqToIso H₂) s₂ t₂ c₂ cell₂ h₂ V z)
    (fun V z => congrArg (conjugateArrow α e) (hC V z)) w
    (fun V z => (hw V z).trans ((congrArg (fun k => _ ≫ k) (hid V z)).trans (Category.comp_id _)))
    c (eqToIso rfl) rfl (eqToIso rfl) rfl hc

end HodgeAtoms
