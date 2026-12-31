module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u₁ u₂ u₃ v₁ v₂ v₃

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a Grothendieck map with a base functor turns a composite with a whiskered
strong transformation into postcomposition by the Grothendieck map of the second factor. -/
theorem grothendieckPrecomp_map_comp_whiskerLeft
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (K : D ⥤ C) {A : LocallyDiscrete D ⥤ᵖ Cat.{v₃, u₃}}
    {Z W : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    (c : A ⟶ K.toPseudofunctor.comp Z) (e : Z ⟶ W)
    {u u' : A.Grothendieck} (g : u ⟶ u') :
    (grothendieckPrecomp K W).map
        ((Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e)).map g) =
      (Pseudofunctor.Grothendieck.map e).map
        ((grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map c).map g)) := by
  refine grothHom_ext rfl ?_
  dsimp only [grothendieckPrecomp]
  simp only [Pseudofunctor.Grothendieck.map_map_fiber]
  refine heq_of_eq ?_
  rw [Pseudofunctor.StrongTrans.comp_naturality_inv_app]
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing a Grothendieck lift arrow with a strong transformation and a vertical
comparison isomorphism preserves the underlying base morphism. -/
theorem postcomp_base
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (K : D ⥤ C) {A : LocallyDiscrete D ⥤ᵖ Cat.{v₃, u₃}}
    {Z W : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    {c : A ⟶ K.toPseudofunctor.comp Z} {c' : A ⟶ K.toPseudofunctor.comp W}
    (e : Z ⟶ W)
    (ρ : Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e) ≅
      Pseudofunctor.Grothendieck.map c')
    (hρ : ∀ x, (ρ.hom.app x).base = 𝟙 x.base)
    {z : Z.Grothendieck} {u : A.Grothendieck}
    (χ : z ⟶ (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map c).obj u)) :
    ((Pseudofunctor.Grothendieck.map e).map χ ≫
      (grothendieckPrecomp K W).map (ρ.hom.app u)).base = χ.base := by
  rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
    Pseudofunctor.Grothendieck.map_map_base]
  have hK : ((grothendieckPrecomp K W).map (ρ.hom.app u)).base = 𝟙 (K.obj u.base) := by
    change K.map (X := u.base) (Y := u.base) (ρ.hom.app u).base = 𝟙 (K.obj u.base)
    rw [hρ u, K.map_id]
  rw [hK]
  exact Category.comp_id (X := z.base) (Y := K.obj u.base) χ.base

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing a Grothendieck lift family with a strong transformation and a comparison
isomorphism preserves compatibility with fibre morphisms. -/
theorem postcomp_fiber
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (K : D ⥤ C) {A : LocallyDiscrete D ⥤ᵖ Cat.{v₃, u₃}}
    {Z W : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    {c : A ⟶ K.toPseudofunctor.comp Z} {c' : A ⟶ K.toPseudofunctor.comp W}
    (e : Z ⟶ W)
    (ρ : Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e) ≅
      Pseudofunctor.Grothendieck.map c')
    {z : Z.Grothendieck} {u u' : A.Grothendieck}
    {χ : z ⟶ (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map c).obj u)}
    {χ' : z ⟶ (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map c).obj u')}
    (g : u ⟶ u')
    (ha : χ ≫ (grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map c).map g) = χ') :
    ((Pseudofunctor.Grothendieck.map e).map χ ≫
        (grothendieckPrecomp K W).map (ρ.hom.app u)) ≫
      (grothendieckPrecomp K W).map ((Pseudofunctor.Grothendieck.map c').map g) =
    (Pseudofunctor.Grothendieck.map e).map χ' ≫
      (grothendieckPrecomp K W).map (ρ.hom.app u') := by
  have hnat : (grothendieckPrecomp K W).map
        ((Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e)).map g) ≫
      (grothendieckPrecomp K W).map (ρ.hom.app u') =
    (grothendieckPrecomp K W).map (ρ.hom.app u) ≫
      (grothendieckPrecomp K W).map ((Pseudofunctor.Grothendieck.map c').map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ρ.hom.naturality g]
  have hAD : (Pseudofunctor.Grothendieck.map e).map χ ≫
      (grothendieckPrecomp K W).map
        ((Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e)).map g) =
      (Pseudofunctor.Grothendieck.map e).map χ' := by
    rw [grothendieckPrecomp_map_comp_whiskerLeft, ← Functor.map_comp, ha]
  rw [Category.assoc, ← hnat, ← Category.assoc, hAD]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing a Grothendieck lift family with a strong transformation and a comparison
isomorphism preserves compatibility with reversed morphisms of the presentation. -/
theorem postcomp_morph
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (K : D ⥤ C) {A : LocallyDiscrete D ⥤ᵖ Cat.{v₃, u₃}}
    {Z W : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    {c : A ⟶ K.toPseudofunctor.comp Z} {c' : A ⟶ K.toPseudofunctor.comp W}
    (e : Z ⟶ W)
    (ρ : Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e) ≅
      Pseudofunctor.Grothendieck.map c')
    {z z' : Z.Grothendieck} {u u' : A.Grothendieck}
    {r : z' ⟶ z} {rW : (Pseudofunctor.Grothendieck.map e).obj z' ⟶
      (Pseudofunctor.Grothendieck.map e).obj z}
    (hr : rW = (Pseudofunctor.Grothendieck.map e).map r)
    {χ : z ⟶ (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map c).obj u)}
    {χ' : z' ⟶ (grothendieckPrecomp K Z).obj ((Pseudofunctor.Grothendieck.map c).obj u')}
    (g : u ⟶ u')
    (hm : r ≫ χ ≫ (grothendieckPrecomp K Z).map ((Pseudofunctor.Grothendieck.map c).map g) = χ') :
    rW ≫ (((Pseudofunctor.Grothendieck.map e).map χ ≫
          (grothendieckPrecomp K W).map (ρ.hom.app u)) ≫
        (grothendieckPrecomp K W).map ((Pseudofunctor.Grothendieck.map c').map g)) =
      (Pseudofunctor.Grothendieck.map e).map χ' ≫
        (grothendieckPrecomp K W).map (ρ.hom.app u') := by
  have hnat : (grothendieckPrecomp K W).map (ρ.hom.app u) ≫
      (grothendieckPrecomp K W).map ((Pseudofunctor.Grothendieck.map c').map g) =
    (grothendieckPrecomp K W).map
        ((Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e)).map g) ≫
      (grothendieckPrecomp K W).map (ρ.hom.app u') := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← ρ.hom.naturality g]
  have hAD : (Pseudofunctor.Grothendieck.map e).map r ≫
      ((Pseudofunctor.Grothendieck.map e).map χ ≫
        (grothendieckPrecomp K W).map
          ((Pseudofunctor.Grothendieck.map (c ≫ K.toPseudofunctor.whiskerLeft e)).map g)) =
      (Pseudofunctor.Grothendieck.map e).map χ' := by
    rw [grothendieckPrecomp_map_comp_whiskerLeft, ← Functor.map_comp, ← Functor.map_comp, hm]
  rw [hr, Category.assoc ((Pseudofunctor.Grothendieck.map e).map χ)]
  exact chain_four_comp hnat hAD

/-- Conjugating a functorial image by equality transports turns a heterogeneous equality of
morphisms into a strict equality. -/
theorem map_eqToHom_conj_of_heq {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {X₁ X₂ Y₁ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hfg : HEq f g) :
    eqToHom (congrArg F.obj hX).symm ≫ F.map f ≫ eqToHom (congrArg F.obj hY) = F.map g := by
  subst hX
  subst hY
  cases eq_of_heq hfg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Postcomposing a morphism in a Grothendieck construction with an equality transport preserves
the base morphism up to heterogeneous equality. -/
theorem groth_comp_eqToHom_base_heq {C : Type u₁} [Category.{v₁} C]
    {F : LocallyDiscrete C ⥤ᵖ Cat.{v₂, u₂}} {x y₁ y₂ : F.Grothendieck}
    (f : x ⟶ y₁) (h : y₁ = y₂) :
    HEq (f ≫ eqToHom h).base f.base := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact HEq.rfl

/-- Transporting a binary composition identity forward along equality transports on targets. -/
theorem comp_conj_eqToHom_fwd {C : Type u₁} [Category.{v₁} C]
    {X Y₁ Y₂ Z₁ Z₂ : C} (χ : X ⟶ Y₁) (χ' : X ⟶ Z₁)
    (f : Y₁ ⟶ Z₁) (g : Y₂ ⟶ Z₂)
    (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (hfg : eqToHom hY.symm ≫ f ≫ eqToHom hZ = g)
    (ha : χ ≫ f = χ') :
    (χ ≫ eqToHom hY) ≫ g = χ' ≫ eqToHom hZ := by
  subst hY; subst hZ; subst hfg; subst ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transporting a binary composition identity backward along equality transports on targets. -/
theorem comp_conj_eqToHom_bwd {C : Type u₁} [Category.{v₁} C]
    {X Y₁ Y₂ Z₁ Z₂ : C} (χ : X ⟶ Y₂) (χ' : X ⟶ Z₂)
    (f : Y₁ ⟶ Z₁) (g : Y₂ ⟶ Z₂)
    (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (hfg : eqToHom hY.symm ≫ f ≫ eqToHom hZ = g)
    (ha : χ ≫ g = χ') :
    (χ ≫ eqToHom hY.symm) ≫ f = χ' ≫ eqToHom hZ.symm := by
  subst hY; subst hZ; subst hfg; subst ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transporting a ternary composition identity forward along equality transports on targets. -/
theorem morph_conj_eqToHom_fwd {C : Type u₁} [Category.{v₁} C]
    {X' X Y₁ Y₂ Z₁ Z₂ : C} (r : X' ⟶ X) (χ : X ⟶ Y₁) (χ' : X' ⟶ Z₁)
    (f : Y₁ ⟶ Z₁) (g : Y₂ ⟶ Z₂)
    (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (hfg : eqToHom hY.symm ≫ f ≫ eqToHom hZ = g)
    (hm : r ≫ χ ≫ f = χ') :
    r ≫ (χ ≫ eqToHom hY) ≫ g = χ' ≫ eqToHom hZ := by
  subst hY; subst hZ; subst hfg; subst hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transporting a ternary composition identity backward along equality transports on targets. -/
theorem morph_conj_eqToHom_bwd {C : Type u₁} [Category.{v₁} C]
    {X' X Y₁ Y₂ Z₁ Z₂ : C} (r : X' ⟶ X) (χ : X ⟶ Y₂) (χ' : X' ⟶ Z₂)
    (f : Y₁ ⟶ Z₁) (g : Y₂ ⟶ Z₂)
    (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (hfg : eqToHom hY.symm ≫ f ≫ eqToHom hZ = g)
    (hm : r ≫ χ ≫ g = χ') :
    r ≫ (χ ≫ eqToHom hY.symm) ≫ f = χ' ≫ eqToHom hZ.symm := by
  subst hY; subst hZ; subst hfg; subst hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end Stack

end HodgeAtoms

end
