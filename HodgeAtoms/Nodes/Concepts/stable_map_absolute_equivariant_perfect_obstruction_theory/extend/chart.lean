module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.image
public import HodgeAtoms.Nodes.Concepts.stack_map_from_slice_test_diagram

public section
open CategoryTheory Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A marked diagram on chart objects with all ambient arrows induces a
slice family on the image. On the original chart its total comparison
respects the base marking, including the prescribed factorization cell. -/
theorem stackMapFromInducedChart {D : Type 1} [Category.{0} D] {S : D}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {C A G : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0,1}}
    (z : C ⟶ G) (i : A ⟶ G) (a : C ⟶ A)
    (h : ∀ x, (map z).essImage ((map i).obj x))
    (K : C.CoGrothendieck ⥤ InducedCategory G.CoGrothendieck (map z).obj)
    (b : map a ⋙ map i ≅ K ⋙ inducedFunctor (map z).obj)
    (W : InducedCategory G.CoGrothendieck (map z).obj ⥤ F.CoGrothendieck)
    (μ : W ⋙ totalProj F ≅ inducedFunctor (map z).obj ⋙ forget G) :
    ∃ ψ : A ⟶ sliceExtension F,
      ∃ η : map a ⋙ map ψ ⋙ sliceExtensionTotalComparison F ≅ K ⋙ W,
        ∀ x, (totalProj F).map (η.hom.app x) ≫ μ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection F).hom.app ((map ψ).obj ((map a).obj x)) ≫
            (b.hom.app x).base := by
  obtain ⟨L, e, hj⟩ := inducedDiagramOnImage (map z) (map i) h
  obtain ⟨j, he⟩ := hj (map a) K b
  let ν : (L ⋙ W) ⋙ totalProj F ≅ forget A :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L μ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (forget G)
  obtain ⟨ψ, t, ht⟩ := stackMapFromSliceTestDiagram F hF (L ⋙ W) ν
  let η := Functor.isoWhiskerLeft (map a) t ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j W
  refine ⟨ψ, η, ?_⟩
  intro x
  have hv : ν.hom.app ((map a).obj x) =
      μ.hom.app (L.obj ((map a).obj x)) ≫ (e.hom.app ((map a).obj x)).base := by
    simp [ν]
  have hn := μ.hom.naturality (j.hom.app x)
  change (totalProj F).map (W.map (j.hom.app x)) ≫ μ.hom.app (K.obj x) =
    μ.hom.app (L.obj ((map a).obj x)) ≫ (j.hom.app x).hom.base at hn
  have ht' := ht ((map a).obj x)
  rw [hv] at ht'
  have ha : η.hom.app x = t.hom.app ((map a).obj x) ≫ W.map (j.hom.app x) := by
    simp [η]
  rw [ha, Functor.map_comp, Category.assoc, hn, he, ← ht']
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Category.assoc]

end HodgeAtoms
