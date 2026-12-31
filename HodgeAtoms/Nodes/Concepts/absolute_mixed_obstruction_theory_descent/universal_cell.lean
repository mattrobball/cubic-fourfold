module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.normalized
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.neutral_cone

public section
open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A marked section and a marked classifying map admit a comparison
over the projection that realizes the given arrow from the section.
On each test the comparison is fixed by the test map into the source. -/
theorem universalSectionCell {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ V, IsGroupoid (F.obj ⟨V⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (L : Over S ⥤ F.CoGrothendieck)
    (d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _)
    (hd : ∀ V, ∃ h, (d.hom.app V).left = eqToHom h)
    (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
    (e : map t ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ L)
    (he : ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h)
    (U B : Over S) (p : U ⟶ B) (y : F.obj ⟨op B⟩)
    (ε : L.obj U ⟶ (⟨B, y⟩ : F.CoGrothendieck))
    (hε : ε.base = d.hom.app U ≫ p)
    (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
    (i : (c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (sliceExtension F).obj ⟨op B.left⟩ from SliceExtension.mk B.hom y)) :
    let D := (schemeStack U.left).toSchPseudofunctor
    let J := sliceExtensionTotalComparison F
    let s : D ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap U.hom
    let r : D ⟶ (schemeStack B.left).toSchPseudofunctor := schemeStackMap p.left
    ∃ (b : map c ⋙ J ⟶ (Functor.const _).obj (⟨B, y⟩ : F.CoGrothendieck))
      (η : s ≫ t ≅ r ≫ c),
      (∀ x, (b.app x).base.left = eqToHom ((map c).obj x).fiber.2 ≫ x.fiber.down.as) ∧
      ∀ x : D.CoGrothendieck, ∃ g : (schemeStackTotalFunctor S).obj ((map s).obj x) ⟶ U,
        (∃ h, g.left = eqToHom h ≫ x.fiber.down.as) ∧
        J.map ((ι (sliceExtension F) x.base).map
          ((η.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ b.app ((map r).obj x) =
        e.hom.app ((map s).obj x) ≫ L.map g ≫ ε := by
  intro D J s r
  obtain ⟨a, ha, ha'⟩ := neutralClassifyingCone F L d hd t e he U B p y ε hε
  obtain ⟨b, hb⟩ := totalClassifyingArrow F B y c i
  obtain ⟨η, hη⟩ := normalizedClassifyingCell F hF hStk U B y (s ≫ t) c p (L.obj U) ε
    a b ha' hb
  refine ⟨b, η, hb, fun x => ?_⟩
  obtain ⟨g, hg, hp⟩ := ha x
  refine ⟨g, hp, (hη x).trans ?_⟩
  rw [hg, Category.assoc]

end HodgeAtoms.Stack
