module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mapped_projection
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Projecting to the conormal endpoint before applying the scheme
model agrees with projecting the transitivity triangle in that model. -/
theorem markedModelProjection {C E : Type*} [Category.{w} C] [Category.{w} E]
    [Abelian C] [Abelian E] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} E]
    (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {M G : C} (d : M ⟶ G)
    {X A B Y : DerivedCategory.{w} C}
    {j : X ≅ B} {a : A ⟶ B} {b : B ⟶ Y}
    {s : A ≅ (DerivedCategory.singleFunctor C 0).obj G}
    {k : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅
      ((DerivedCategory.singleFunctor C 0).obj M)⟦(1 : ℤ)⟧}
    (μ : X ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)))
    (h : isConormalTransitivityComparison d j a b s k μ)
    {LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : F.mapDerivedCategory.obj X ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj (F.obj G)}
    {closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj (F.obj M))⟦(1 : ℤ)⟧}
    : let e := (cochainDoubleFunctor_mapComplex F (-1)).choose.app (Arrow.mk d)
      isConormalTransitivityComparison (F.map d) etaleIso ambientMap immersionMap
        smoothIso closed (F.mapDerivedCategory.map μ ≫ F.mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map e.inv) →
      F.mapDerivedCategory.map (j.hom ≫ b ≫ conormalTruncationMap k) ≫
        (F.mapDerivedCategorySingleFunctor (-1)).hom.app M =
      etaleIso.hom ≫ immersionMap ≫ conormalTruncationMap closed := by
  intro e h'
  obtain ⟨π,hπ,hc⟩ := markedSchemeProjection F d
    (F.mapDerivedCategory.map μ ≫ F.mapDerivedCategoryFactors.hom.app _) (by
      rw [Category.assoc]
      exact h')
  obtain ⟨p,hp,hd⟩ := h.comp_projection
  have hu : μ ≫ DerivedCategory.Q.map p ≫ (DerivedCategory.singleFunctorIsoCompQ C (-1)).inv.app M =
      j.hom ≫ b ≫ conormalTruncationMap k := by
    let l := ((DerivedCategory.singleFunctors C).shiftIso 1 (-1) 0 (by simp)).app M
    have hv := congrArg (fun m => m ≫ l.hom) hd
    rw [conormalTruncationMap_def]
    simp only [Category.assoc, Iso.app_hom, l, Iso.inv_hom_id_app, Category.comp_id] at hv ⊢
    exact hv
  rw [← hu, F.mapDerivedCategory.map_comp, Category.assoc, markedMappedProjection F d p π hp hπ]
  rw [Category.assoc] at hc
  exact hc

end HodgeAtoms.Stack
