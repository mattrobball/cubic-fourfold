module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests.api

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The base of the pasted chart isomorphism is determined by the
underlying scheme map and the composites with the original chart. -/
theorem chartForwardBase_eq {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {q q' A B : AsSmall.{1} F.CoGrothendieck} (k : q' ⟶ q)
    (T : Over q) (T' : Over q') (γ : T ⟶ (Over.map k).obj T')
    (α : A ⟶ T.left) (β : B ≅ T'.left) (δ : A ⟶ B)
    (hq : α ≫ T.hom = δ ≫ β.hom ≫ T'.hom ≫ k)
    (hb : (AsSmall.down.map α).base.left ≫ (AsSmall.down.map γ.left).base.left =
      (AsSmall.down.map δ).base.left ≫ (AsSmall.down.map β.hom).base.left) :
    α ≫ γ.left ≫ β.inv = δ := by
  let tests := normalSheafChartTests F q rfl
  have : tests.IsEquivalence := (normalSheafChartTests_site F site q rfl).1
  let L : Over.mk (α ≫ T.hom) ⟶ (Over.map k).obj T' :=
    Over.homMk (α ≫ γ.left) (by rw [Category.assoc, Over.w]; rfl)
  let R : Over.mk (α ≫ T.hom) ⟶ (Over.map k).obj T' :=
    Over.homMk (δ ≫ β.hom) (by rw [Category.assoc]; exact hq.symm)
  have h : L = R := by
    apply tests.map_injective
    apply Over.OverMorphism.ext
    change (AsSmall.down.map (α ≫ γ.left)).base.left =
      (AsSmall.down.map (δ ≫ β.hom)).base.left
    rw [Functor.map_comp, Functor.map_comp]
    exact hb
  have hh : α ≫ γ.left = δ ≫ β.hom := congrArg (fun z => z.left) h
  rw [← Category.assoc, hh, Category.assoc, β.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
