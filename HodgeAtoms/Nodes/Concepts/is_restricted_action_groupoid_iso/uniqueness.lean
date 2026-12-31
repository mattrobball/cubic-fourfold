module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.cell_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

/-!
# Uniqueness of restricted descent isomorphisms

If the 2-cells of the restricted action map are determined by their restriction to the unit
section, a restricted descent isomorphism is determined by its pullback to the unit section.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Every automorphism of `q ≫ i` agrees, along a section `w` of `q`, with one that comes from an
automorphism of `i`. -/
theorem exists_whiskerLeft_section_eq {B : Type*} [Bicategory B] {a b c : B} (w : a ⟶ b)
    (q : b ⟶ a) (i : a ⟶ c) (E : w ≫ q = 𝟙 a) (α : q ≫ i ≅ q ≫ i) :
    ∃ g : i ≅ i, Bicategory.whiskerLeftIso w (Bicategory.whiskerLeftIso q g) =
      Bicategory.whiskerLeftIso w α := by
  let e : w ≫ q ≫ i ≅ i :=
    (Bicategory.associator w q i).symm ≪≫ Bicategory.whiskerRightIso (eqToIso E) i ≪≫
      Bicategory.leftUnitor i
  have key : ∀ g : i ⟶ i, w ◁ q ◁ g ≫ e.hom = e.hom ≫ g := by
    intro g
    have h1 : (w ≫ q) ◁ g ≫ (eqToIso E).hom ▷ i = (eqToIso E).hom ▷ i ≫ 𝟙 a ◁ g :=
      Bicategory.whisker_exchange _ _
    have h2 : w ◁ q ◁ g ≫ (Bicategory.associator w q i).inv =
        (Bicategory.associator w q i).inv ≫ (w ≫ q) ◁ g := by
      simp
    have h3 : 𝟙 a ◁ g ≫ (Bicategory.leftUnitor i).hom = (Bicategory.leftUnitor i).hom ≫ g := by
      simp
    change w ◁ q ◁ g ≫ (Bicategory.associator w q i).inv ≫ (eqToIso E).hom ▷ i ≫
      (Bicategory.leftUnitor i).hom = ((Bicategory.associator w q i).inv ≫ (eqToIso E).hom ▷ i ≫
      (Bicategory.leftUnitor i).hom) ≫ g
    rw [reassoc_of% h2, reassoc_of% h1, h3]
    simp only [Category.assoc]
  refine ⟨e.symm ≪≫ Bicategory.whiskerLeftIso w α ≪≫ e, Iso.ext ?_⟩
  rw [← cancel_mono e.hom]
  refine (key _).trans ?_
  simp

/-- Two maps to a 2-fibre product over a scheme that have the same first component and second
components related by a 2-cell are related by a 2-cell over the given one. -/
theorem exists_twoFibreProductCell {S : Scheme.{u}} {A X T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S)) (g : StackInGroupoids.Hom X (schemeStack S))
    (m₁ m₂ : StackInGroupoids.Hom T (twoFibreProductStack f g))
    (e : m₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g) =
      m₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g))
    (b : Cell(T, X; m₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      m₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g))) :
    ∃ s : Cell(T, twoFibreProductStack f g; m₁, m₂),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s
        (TauCeti.Stack.twoFiberProduct.snd f g) = b :=
  ⟨twoFibreProductHomIso f g (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ e) b,
    twoFibreProductHomIso_whiskerRight_snd f g _ _⟩

/-- A restricted descent isomorphism is determined by its pullback along the unit section, when
maps to the action product are determined by their two components, and the automorphisms of the
action map followed by the restriction map by their restriction to the unit section. -/
theorem IsRestrictedActionGroupoidIso.eq_of_unit
    {F X TF TX A U : StackInGroupoids.{u}} {g : StackInGroupoids.Hom TX A}
    {i : StackInGroupoids.Hom F X} {coord : StackInGroupoids.Hom U A}
    {g' : StackInGroupoids.Hom TF U} {p a : StackInGroupoids.Hom TX X}
    {p' a' : StackInGroupoids.Hom TF F} {w : StackInGroupoids.Hom F TF}
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (Ea : w.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (rigid : ∀ α β : Cell(TF, X; a'.vcomp i, a'.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w β → α = β)
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hTX : IsDeligneMumford TX} {hTF : IsDeligneMumford TF}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δ₁ δ₂ : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)}
    (h₁ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ δ₁)
    (h₂ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ δ₂)
    (hw : (dmStackDerivedPullback w hTF hF).mapIso δ₁ =
      (dmStackDerivedPullback w hTF hF).mapIso δ₂) : δ₁ = δ₂ := by
  obtain ⟨m₁, e₁, b₁, c₁, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h₁
  obtain ⟨m₂, e₂, b₂, c₂, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h₂
  obtain ⟨s, hs⟩ := lift m₁ m₂ (e₁.trans e₂.symm) (b₁.symm ≪≫ b₂)
  let sa := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a
  let c : Cell(TF, X; a'.vcomp i, m₁.vcomp a) := c₂ ≪≫ sa.symm
  have hb : b₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b₂ := by
    rw [hs, Iso.self_symm_id_assoc]
  have hc : c ≪≫ sa = c₂ := by
    change (c₂ ≪≫ sa.symm) ≪≫ sa = c₂
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have h2 := fixedObstructionDescentIso_change_map i hX hF hTX hTF p a p' a' s b₁ c K δ
  rw [hb, hc] at h2
  obtain ⟨g, hg⟩ := exists_whiskerLeft_section_eq (B := SchPseudofunctor.{u}) w a' i Ea
    (c ≪≫ c₁.symm)
  have hg' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g = c ≪≫ c₁.symm :=
    rigid _ _ hg
  have hc' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ c₁ = c := by
    rw [hg', Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have h3 := fixedObstructionDescentIso_eq_of_section i hX hF hTX hTF m₁ p a p' a' Ea g b₁ c₁ K δ
  rw [hc', ← h2] at h3
  exact (h3 hw.symm).symm

end HodgeAtoms
