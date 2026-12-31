module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.is_groupoid_valued
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.total_category

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two maps of a total category with groupoid fibres over the same map of bases differ by a
unique vertical endomorphism of their source. -/
theorem existsUnique_vertical_endomorphism {C : Type*} [Category* C] {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (hZ : ∀ U : Cᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) {X Y : Z.CoGrothendieck} (a c : X ⟶ Y)
    (h : a.base = c.base) : ∃! v : X ⟶ X, v.base = 𝟙 X.base ∧ v ≫ a = c := by
  obtain ⟨U, x⟩ := X
  have : ∀ V, IsGroupoid (Z.obj V) := fun V => hZ V.as
  obtain ⟨φ, hφ, hu⟩ := existsUnique_vertical_comp (F := Z) (x := x) (y := x) a c h.symm
  refine ⟨(Pseudofunctor.CoGrothendieck.ι Z U).map φ, ⟨rfl, hφ⟩, ?_⟩
  rintro ⟨b, v⟩ ⟨hb, hv⟩
  change b = 𝟙 U at hb
  subst hb
  have h₁ : (⟨𝟙 U, v⟩ : (⟨U, x⟩ : Z.CoGrothendieck) ⟶ ⟨U, x⟩) =
      (Pseudofunctor.CoGrothendieck.ι Z U).map
        (v ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app x) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    change v = (v ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app x) ≫
      (Z.mapId ⟨op U⟩).inv.toNatTrans.app x
    rw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]
    exact (Category.comp_id v).symm
  rw [h₁] at hv ⊢
  exact congrArg (Pseudofunctor.CoGrothendieck.ι Z U).map (hu _ hv)

/-- Two maps of torsors over the same map of bases, the source having a section, differ by the
translation of the source by a unique point of the group. -/
theorem existsUnique_translation_comp {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U)
    {R : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (a c : (⟨U, q⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶ R)
    (h : a.base = c.base) :
    ∃! g : U ⟶ G.X, verticalBaseAt G q (pointedTorsorTranslation G q s hs g) ≫ a = c := by
  have hG (V : (Over S)ᵒᵖ) : IsGroupoid ((quotientSlice G.X (Over.mk (𝟙 S))).obj ⟨V⟩) := by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) V.unop)
    infer_instance
  obtain ⟨v, ⟨hv, hva⟩, huniq⟩ := existsUnique_vertical_endomorphism hG a c h
  obtain ⟨β, hβ⟩ := exists_verticalBaseAt_of_base_eq_id G q v hv
  have hu (β' : QuotientStackHom q q) :
      ((torsorTotalSpace G).map (verticalBaseAt G q β')).hom = β'.u :=
    congrArg Mod.Hom.hom (torsorTotalSpace_verticalBaseAt G q β')
  obtain ⟨g, hg, hg'⟩ := pointedTorsorHom_existsUnique_groupPoint G s hs s hs β
  refine ⟨g, ?_, fun g' h' => hg' g' ?_⟩
  · have h₃ : pointedTorsorTranslation G q s hs g = β :=
      pointedTorsorHom_ext_of_section G s hs
        ((pointedTorsorTranslation_section G q s hs g).trans hg.symm)
    exact (congrArg (fun t => verticalBaseAt G q t ≫ a) h₃).trans
      ((congrArg (fun w => w ≫ a) hβ.symm).trans hva)
  · have h₄ : verticalBaseAt G q (pointedTorsorTranslation G q s hs g') = verticalBaseAt G q β :=
      (huniq _ ⟨rfl, h'⟩).trans hβ
    have h₅ : (pointedTorsorTranslation G q s hs g').u = β.u := by
      rw [← hu, ← hu, h₄]
    rw [← h₅]
    exact pointedTorsorTranslation_section G q s hs g'

end HodgeAtoms.Stack
