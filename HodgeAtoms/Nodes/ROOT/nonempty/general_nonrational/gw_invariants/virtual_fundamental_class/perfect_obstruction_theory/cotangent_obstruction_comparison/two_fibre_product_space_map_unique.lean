module

public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Two morphisms of algebraic spaces `u, v : X ⟶ Y` are equal if their induced stack morphisms
become 2-isomorphic after postcomposing with a bicategorical equivalence `e` out of
`ofAlgSpace Y`. -/
theorem algSpaceMap_eq_of_comp_bicategoricalEquivalence_iso
    {X Y : AlgSpace.{u}} {P : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence (ofAlgSpace Y).toSchPseudofunctor P.toSchPseudofunctor)
    {u v : X ⟶ Y}
    (ξ : Cell(ofAlgSpace X, P;
      (algebraicSpaceStackMap u).vcomp e.hom,
      (algebraicSpaceStackMap v).vcomp e.hom)) :
    u = v := by
  let uS : (ofAlgSpace X).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor :=
    algebraicSpaceStackMap u
  let vS : (ofAlgSpace X).toSchPseudofunctor ⟶ (ofAlgSpace Y).toSchPseudofunctor :=
    algebraicSpaceStackMap v
  let η : Cell(ofAlgSpace X, ofAlgSpace Y;
      algebraicSpaceStackMap u, algebraicSpaceStackMap v) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) uS).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uS e.unit ≪≫
      (Pseudofunctor.StrongTrans.associator uS e.hom e.inv).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ξ e.inv ≪≫
      Pseudofunctor.StrongTrans.associator vS e.hom e.inv ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) vS e.unit.symm ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) vS
  exact ObjectProperty.hom_ext _
    (CategoryTheory.Pseudofunctor.eq_of_ofPresheafMap_modification η.hom.as)

/-- Two morphisms `u, v : X ⟶ Y` of algebraic spaces into an algebraic-space model `Y` of a
2-fibre product `E ×_Base H` (via a bicategorical equivalence `r = e.hom`) are equal if the
corresponding stack morphisms `L₁, L₂ : ofAlgSpace X ⟶ E ×_Base H` have 2-isomorphic projections
to `E` and `H` compatible with `twoFibreProductComm f g`. -/
theorem twoFibreProductSpaceMap_eq_of_proj_iso
    {E Base H : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    (g : StackInGroupoids.Hom H Base)
    {X Y : AlgSpace.{u}}
    (r : StackInGroupoids.Hom (ofAlgSpace Y) (twoFibreProductStack f g))
    (e : Bicategory.Equivalence (ofAlgSpace Y).toSchPseudofunctor
      (twoFibreProductStack f g).toSchPseudofunctor)
    (hr : r = e.hom)
    {u v : X ⟶ Y}
    {L₁ L₂ : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f g)}
    (φ₁ : Cell(ofAlgSpace X, twoFibreProductStack f g;
      (algebraicSpaceStackMap u).vcomp r, L₁))
    (φ₂ : Cell(ofAlgSpace X, twoFibreProductStack f g;
      (algebraicSpaceStackMap v).vcomp r, L₂))
    (μ₁ : Cell(ofAlgSpace X, E;
      L₁.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g),
      L₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)))
    (μ₂ : Cell(ofAlgSpace X, H;
      L₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g),
      L₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)))
    (hcompat :
      Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μ₁.hom f ≫
        (Pseudofunctor.StrongTrans.associator L₂
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
        Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) L₂
          (twoFibreProductComm.{u, u + 1} f g).hom ≫
        (Pseudofunctor.StrongTrans.associator L₂
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv =
      (Pseudofunctor.StrongTrans.associator L₁
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
        Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) L₁
          (twoFibreProductComm.{u, u + 1} f g).hom ≫
        (Pseudofunctor.StrongTrans.associator L₁
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv ≫
        Bicategory.whiskerRight (B := SchPseudofunctor.{u}) μ₂.hom g) :
    u = v := by
  subst hr
  let f' : E.toSchPseudofunctor ⟶ Base.toSchPseudofunctor := f
  let g' : H.toSchPseudofunctor ⟶ Base.toSchPseudofunctor := g
  let L₁' : (ofAlgSpace X).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct f g := L₁
  let L₂' : (ofAlgSpace X).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct f g := L₂
  let p₁ : TauCeti.Stack.twoFiberProduct f g ⟶ E.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let p₂ : TauCeti.Stack.twoFiberProduct f g ⟶ H.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  have huniq := (twoFibreProduct_universal.{u, u + 1} (F := E.toSchPseudofunctor)
    (G := Base.toSchPseudofunctor) (H := H.toSchPseudofunctor) f g
    (ofAlgSpace X).toSchPseudofunctor).2
  obtain ⟨ν, ⟨hν₁, hν₂⟩, _⟩ := huniq L₁' L₂' μ₁.hom μ₂.hom hcompat
  have hinv_aux : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {A B C D E' : 𝓑}
      {l₁ l₂ : A ⟶ B} {p₁' : B ⟶ C} {p₂' : B ⟶ D} {ff : C ⟶ E'} {gg : D ⟶ E'}
      (k : p₁' ≫ ff ≅ p₂' ≫ gg) (m₁ : l₁ ≫ p₁' ≅ l₂ ≫ p₁') (m₂ : l₁ ≫ p₂' ≅ l₂ ≫ p₂'),
      m₁.hom ▷ ff ≫ (α_ l₂ p₁' ff).hom ≫ l₂ ◁ k.hom ≫ (α_ l₂ p₂' gg).inv =
        (α_ l₁ p₁' ff).hom ≫ l₁ ◁ k.hom ≫ (α_ l₁ p₂' gg).inv ≫ m₂.hom ▷ gg →
      m₁.inv ▷ ff ≫ (α_ l₁ p₁' ff).hom ≫ l₁ ◁ k.hom ≫ (α_ l₁ p₂' gg).inv =
        (α_ l₂ p₁' ff).hom ≫ l₂ ◁ k.hom ≫ (α_ l₂ p₂' gg).inv ≫ m₂.inv ▷ gg := by
    intro 𝓑 _ A B C D E' l₁ l₂ p₁' p₂' ff gg k m₁ m₂ h
    calc m₁.inv ▷ ff ≫ (α_ l₁ p₁' ff).hom ≫ l₁ ◁ k.hom ≫ (α_ l₁ p₂' gg).inv
        = m₁.inv ▷ ff ≫ ((α_ l₁ p₁' ff).hom ≫ l₁ ◁ k.hom ≫ (α_ l₁ p₂' gg).inv ≫ m₂.hom ▷ gg) ≫
            m₂.inv ▷ gg := by
          simp only [Category.assoc]
          rw [← Bicategory.comp_whiskerRight, Iso.hom_inv_id, Bicategory.id_whiskerRight,
            Category.comp_id]
      _ = m₁.inv ▷ ff ≫ (m₁.hom ▷ ff ≫ (α_ l₂ p₁' ff).hom ≫ l₂ ◁ k.hom ≫ (α_ l₂ p₂' gg).inv) ≫
            m₂.inv ▷ gg := by
          rw [← h]
      _ = (α_ l₂ p₁' ff).hom ≫ l₂ ◁ k.hom ≫ (α_ l₂ p₂' gg).inv ≫ m₂.inv ▷ gg := by
          simp only [Category.assoc]
          rw [← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id, Bicategory.id_whiskerRight,
            Category.id_comp]
  have hcompat_inv := hinv_aux (𝓑 := SchPseudofunctor.{u})
    (l₁ := L₁') (l₂ := L₂') (p₁' := p₁) (p₂' := p₂) (ff := f') (gg := g')
    (twoFibreProductComm.{u, u + 1} f g) μ₁ μ₂ hcompat
  obtain ⟨ν', ⟨hν'₁, hν'₂⟩, _⟩ := huniq L₂' L₁' μ₁.inv μ₂.inv hcompat_inv
  let νIso : L₁' ≅ L₂' :=
    { hom := ν
      inv := ν'
      hom_inv_id := TauCeti.Stack.twoFiberProduct.hom_ext f g
        (by rw [Bicategory.comp_whiskerRight, hν₁, hν'₁, Bicategory.id_whiskerRight]; exact μ₁.hom_inv_id)
        (by rw [Bicategory.comp_whiskerRight, hν₂, hν'₂, Bicategory.id_whiskerRight]; exact μ₂.hom_inv_id)
      inv_hom_id := TauCeti.Stack.twoFiberProduct.hom_ext f g
        (by rw [Bicategory.comp_whiskerRight, hν'₁, hν₁, Bicategory.id_whiskerRight]; exact μ₁.inv_hom_id)
        (by rw [Bicategory.comp_whiskerRight, hν'₂, hν₂, Bicategory.id_whiskerRight]; exact μ₂.inv_hom_id) }
  exact algSpaceMap_eq_of_comp_bicategoricalEquivalence_iso e (φ₁ ≪≫ νIso ≪≫ φ₂.symm)

end HodgeAtoms.Stack
